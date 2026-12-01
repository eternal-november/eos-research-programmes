from pathlib import Path
from itertools import combinations
import json,sys
from contextlib import ExitStack
import numpy as np
from early import ROOT,setup,cuts,sweep,ACCEL,USE,EPS
from crash_adapter import opportunity,is_connected
from constrained_omrs import EdgeInteraction
from roles import Book,Role

def compile_roles(c,live,pairs,scopes,desired,incident):
    actors={}
    for i in sorted(live):
        edges=tuple((int(j if i==a else a),1 if i==a else -1,tuple(map(float,desired[a,j])))
                    for a,j in sorted(scopes) if i in (a,j))
        inert=tuple(sorted(j if i==a else a for a,j in pairs if (a,j) not in scopes and i in (a,j)))
        actors[i]=Role(Book(i,incident,c.dimension,c.collision_distance,c.sensing_distance,c.config,edges,inert))
    return actors

def rollout(s,c,r,k,dead,edge,drift,lagged,signal,method,workers=None):
    live,possible,orig=opportunity(s,r,k,dead)
    live=set(map(int,live));dead=int(dead)
    active=orig|{edge}
    assert not is_connected(live,orig) and is_connected(live,active)
    vertices=sorted(live|{dead});pairs=tuple(combinations(vertices,2));survivors=tuple(sorted(live))
    inert=tuple(e for e in pairs if e not in active)
    if lagged is not None:assert lagged in live
    incident=f'fixture:{s.dimension}:{dead}:{k}'
    fixed=compile_roles(c,live,pairs,active,r.desired_edge_history[k],incident)
    old=compile_roles(c,live,pairs,orig,r.desired_edge_history[k],incident)
    if workers is not None:
        from role_process import spawned
        fixed={i:workers.enter_context(spawned(a.book,ROOT)) for i,a in fixed.items()}
    unchanged={i for i in live if fixed[i].signature==old[i].signature}
    assert unchanged==live-set(edge)
    labels={i:{j:fixed[j].signature for j in fixed[i].wire} for i in live}
    expected_hold={j if i==lagged else i for i,j in active if lagged in (i,j) and
                   (signal=='missing' or (lagged in edge and signal=='stale'))}
    own_at_use=None
    assert abs(s.dt-.01)<1e-12
    if signal=='current':assert lagged is None
    elif method=='blanket':expected_hold={i for i in live if lagged in fixed[i].wire}
    elif method=='unbound':expected_hold=set()
    live_mask=np.asarray([i in live for i in range(s.num_robots)])
    ed=[EdgeInteraction(e,r.desired_edge_history[k][e]) for e in sorted(active)]
    o=[EdgeInteraction(e,r.desired_edge_history[k][e]) for e in sorted(orig)]
    inv=tuple(e for e in pairs if e not in orig)
    p=r.positions[k].copy();v=r.velocities[k].copy()
    if drift=='stationary':v[dead]=0.
    start=p.copy()
    low=np.inf;high=0.;gap=np.inf;alt=0.;raw=0;msg=0;flag=False
    for tau in range(USE):
        observed=v.copy();observed[dead]=0.
        def local(a):
            i=a.book.role
            mask={i,*a.wire,*[j for j in a.book.collision if np.linalg.norm(p[i]-p[j])<c.sensing_distance]}
            save[i]=len(mask)-1
            return a.measure(k+tau,{j:(p[j],observed[j]) for j in mask})
        save={}
        stages={i:local(a) for i,a in fixed.items()}
        errors={i:x[1] for i,x in stages.items()}
        if signal=='missing':errors.pop(lagged)
        if signal=='stale':errors[lagged]=local(old[lagged])[1]
        # Same primitive access. The whole-state control is ONLY an offline
        # independent oracle for fully valid uses, or for trace qualification.
        exact=c.control(p,observed,ed,live_mask,collision_pairs=inert)
        if signal=='stale' and tau==0:
            previous=c.control(p,observed,o,live_mask,collision_pairs=inv)
            assert np.allclose(errors[lagged].body,previous['v_tilde'][lagged],rtol=0,atol=1e-9)
        u=np.zeros_like(p)
        for i,a in fixed.items():
            inputs={j:errors[j] for j in a.wire if j in errors}
            status='unbound' if method=='unbound' else 'scoped'
            if method=='blanket' and signal=='stale':inputs.pop(lagged,None)
            x,missing=a.apply(k+tau,stages[i][0],labels[i],inputs,status)
            ref=np.zeros(s.dimension) if i in expected_hold else exact['u'][i]
            if method=='oracle':x=ref
            else:
                assert bool(missing)==(i in expected_hold)
                if status!='unbound':assert np.allclose(x,ref,atol=2e-10,rtol=1e-10),(i,x,ref)
                else:alt=max(alt,float(np.linalg.norm(x-ref)))
            u[i]=x
            raw+=save[i]
            msg+=len(inputs)
        norm=np.linalg.norm(u,axis=1)
        u*=np.minimum(1.,ACCEL/np.maximum(norm,1e-20))[:,None]
        for i,j in pairs:
            low_i,high_i=sweep(p[i]-p[j],v[i]-v[j],u[i]-u[j],s.dt,
                                 'polynomial' if method=='oracle' else 'bezier')
            low=min(low,low_i)
            if (i,j) in active:high=max(high,high_i)
        if low<s.collision_distance+EPS or high>s.sensing_distance-EPS:
            flag=True
            break # evaluator, not runtime oracle: never execute later steps after failed certificate
        if tau==62:
            pp=p+.005*v+.5*.005**2*u
            own_at_use={i:round(float(np.linalg.norm(pp[i]-start[i])),8) for i in sorted(live)}
        p[vertices]+=s.dt*v[vertices]+.5*s.dt**2*u[vertices]
        v+=s.dt*u
    moves={int(i):round(float(np.linalg.norm(p[i]-start[i])),8) for i in sorted(live)}
    moved=max(moves.values())
    return dict(holds=sorted(expected_hold),qualified=not flag,moved=round(moved,8),members=moves,at_use=own_at_use,
                low=round(low,8),high=round(high,8),difference=round(alt,8),
                values=msg,local_samples=raw)

def examine(dim):
    s,c,r=setup(dim)
    for q in s.leave_requests:
        k,m,e=cuts(dim,s,r,q)
        live,_,orig=opportunity(s,r,k,q.robot)
        for actor in [None,*sorted(map(int,live))]:
          for sig in (['current'] if actor is None else ['stale','missing']):
           for drift in ['stationary','coast']:
            row=rollout(s,c,r,k,q.robot,e,drift,actor,sig,'scoped')
            o=rollout(s,c,r,k,q.robot,e,drift,actor,sig,'oracle')
            assert row['at_use']==o['at_use'] and row['moved']==o['moved'] and row['qualified']==o['qualified'] and row['holds']==o['holds'],(dim,q.robot,k,actor,sig,row,o)
            if dim==3 and int(q.robot)==1 and drift=='coast' and sig=='stale' and actor in (3,4):
                with ExitStack() as group:
                    separated=rollout(s,c,r,k,q.robot,e,drift,actor,sig,'scoped',group)
                assert separated==row
            b=rollout(s,c,r,k,q.robot,e,drift,actor,sig,'blanket') if sig=='stale' else row
            n=rollout(s,c,r,k,q.robot,e,drift,actor,sig,'unbound') if sig=='stale' else None
            assert row['qualified'] and o['qualified'] and b['qualified']
            print(json.dumps(dict(dimension=dim,failed=int(q.robot),start=k,edge=list(map(int,e)),actor=actor,drift=drift,signal=sig,scoped=row,blanket=b,unbound=n)),flush=True)

if __name__=='__main__':
 for d in (2,3):examine(d)
