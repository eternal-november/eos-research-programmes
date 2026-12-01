"""Civil point-mass formation feedback and service over one modeled byte account."""
from pathlib import Path
from itertools import combinations
from collections import Counter
from contextlib import closing
import argparse,sys,math,struct,json
import numpy as np
ROOT=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(ROOT/'transport'))
from radio_io import Radio
from early import setup,cuts,sweep,ACCEL,USE,EPS
from crash_adapter import opportunity,is_connected
from roles import Error
from constrained_omrs import EdgeInteraction
from replay import compile_roles
NAME={i:x for i,x in enumerate(('J','A','B','C','Surface2','Private','Far'))}
RESERVE=48 # actual named old source -> each bridge peer; no other old cost at this endpoint
BORDER=.035

def raw(codec,err,old,dim):
    epoch=err.tick*2+int(old)
    assert type(old) is bool and 0<=err.tick<32768
    if codec=='fixed8':
        values=tuple(int(round(x*64.)) for x in err.body)
        assert all(-128<=x<=127 for x in values)
        fmt='b'
    else:
        values=err.body
        fmt={'float16':'e','float32':'f'}[codec]
    return struct.pack('>H'+fmt*dim,epoch,*values)

def decode(codec,identity,books,packet,dim):
    hdr,*body=struct.unpack('>H'+{'fixed8':'b','float16':'e','float32':'f'}[codec]*dim,packet)
    stamp,version=divmod(hdr,2)
    return Error(identity,stamp,books[version],tuple(v/64 for v in body) if codec=='fixed8' else tuple(body))

class Port:
    """Endpoint's separate tentative TX/RX counters with pre-booked old service."""
    def __init__(self,limit,owed=0):
        self.usable=limit-owed
        self.tx=self.rx=0
    def next(self,n,field):
        return getattr(self,field)+n<=self.usable
    def paid(self,n,field):
        setattr(self,field,getattr(self,field)+n)

def simulate(s,c,r,k,dead,edge,body,mode,codec,limit,loss,actual_old=RESERVE,reserved=RESERVE):
    live,_,orig=opportunity(s,r,k,dead)
    live=set(map(int,live));dead=int(dead);edge=tuple(map(int,edge))
    active=orig|{edge}
    assert not is_connected(live,orig) and is_connected(live,active)
    vertices=sorted(live|{dead});pairs=list(combinations(vertices,2))
    incident=f'charged:{s.dimension}:{k}:{dead}'
    known=compile_roles(c,live,pairs,active,r.desired_edge_history[k],incident)
    before=compile_roles(c,live,pairs,orig,r.desired_edge_history[k],incident)
    wire=[(i,j) for i in sorted(live) for j in sorted(known[i].wire)]
    wire_cost={'fixed8':1,'float16':2,'float32':4}[codec]*s.dimension+2
    # Compile one cut-indexed transmit invitation per endpoint at installation.
    # Budget even missing arrivals, so peers never need each other's online counters.
    ports={i:Port(limit,reserved if i in edge else 0) for i in live}
    grants=set()
    for cut in range(USE):
        for i,j in wire:
            src,dst=ports[i],ports[j]
            if src.next(wire_cost,'tx') and dst.next(wire_cost,'rx'):
                grants.add((cut,i,j))
                src.paid(wire_cost,'tx')
                dst.paid(wire_cost,'rx')
    assert len(wire)<20 and abs(s.dt-.01)<1e-12
    # Strong bound independent of the greedy remainder: any complete
    # round needs one packet per ordered formation edge.
    prefix=min(64,min((limit-(reserved if i in edge else 0))//(len(known[i].wire)*wire_cost)
                      for i in live))
    assert sum(all((cut,i,j) in grants for i,j in wire) for cut in range(64))==prefix
    live_mask=np.asarray([i in live for i in range(s.num_robots)])
    ed=[EdgeInteraction(e,r.desired_edge_history[k][e]) for e in sorted(active)]
    inert=tuple(z for z in pairs if z not in active)
    p=r.positions[k].copy();v=r.velocities[k].copy()
    if body=='still':v[dead]=0.
    start=p.copy(); stats=Counter(); ls=np.inf; hs=0.;at_use=None; link_at_use=None
    max_relative_error=0.
    lagged=(edge[0] if mode=='affected' else next((i for i in sorted(live) if i not in edge),None) if mode=='unaffected' else None)
    assert mode!='unaffected' or lagged is not None
    with closing(Radio(limit)) as rb:
        def try_send(t,cut,i,j,packet,drop):
            m=len(packet)
            assert m==wire_cost
            if (cut,i,j) not in grants:
                stats['declined']+=1;return None
            a,b,got,nt,nr=rb.send(t,NAME[i],NAME[j],packet,drop)
            assert a and b==(not drop) and got==(None if drop else packet),(limit,codec,t,nt,nr)
            stats['txbytes']+=m
            stats['rxbytes']+=m*int(b)
            return got
        assert rb.send('.00001','Side','P',b'Q')[2]==b'Q'
        # No old duty may be consumed to admit this newly offered stream.
        for tau in range(USE):
            obs=v.copy();obs[dead]=0.
            def local(role):
                i=role.book.role
                focus={i,*role.wire,*[j for j in role.book.collision if np.linalg.norm(p[i]-p[j])<c.sensing_distance]}
                return role.measure(k+tau,{j:(p[j],obs[j]) for j in focus})
            hits={i:local(a) for i,a in known.items()}
            msg={i:hits[i][1] for i in live}
            if lagged is not None:
                msg[lagged]=local(before[lagged])[1]
            deliver={i:{} for i in live}
            for bidx,(i,j) in enumerate(wire,1):
                allow_lost=(loss and tau==24 and (i,j)==edge)
                packet=raw(codec,msg[i],i==lagged,s.dimension)
                x=try_send(f'{tau/100+bidx/10000:.5f}',tau,i,j,packet,allow_lost)
                if x is not None:
                    q=decode(codec,i,(known[i].signature,before[i].signature),x,s.dimension)
                    deliver[j][i]=q
            u=np.zeros_like(p)
            reference=c.control(p,obs,ed,live_mask,collision_pairs=inert)['u'] if codec=='fixed8' else None
            for i,a in known.items():
                q,held=a.apply(k+tau,hits[i][0],{j:known[j].signature for j in a.wire},deliver[i])
                u[i]=q
                if reference is not None and not held:
                    error=float(np.linalg.norm(q-reference[i]))
                    bound=c.config.k2*len(a.wire)*math.sqrt(s.dimension)/128.
                    assert error<=bound+1e-10
                    max_relative_error=max(max_relative_error,error)
                stats['coast']+=int(bool(held))
            magnitude=np.linalg.norm(u,axis=1)
            u*=np.minimum(1.,ACCEL/np.maximum(magnitude,1e-20))[:,None]
            # Sensing at tau, deliver during the 2ms coast subinterval,
            # then the actuator may use only frames actually received by .002.
            assert bidx*.0001<.002
            for dt,apply in ((.002,np.zeros_like(u)),(.008,u)):
                for i,j in pairs:
                    lo,hi=sweep(p[i]-p[j],v[i]-v[j],apply[i]-apply[j],dt,'polynomial')
                    ls=min(ls,lo)
                    if (i,j) in active:hs=max(hs,hi)
                if ls<=s.collision_distance+EPS or hs>=s.sensing_distance-EPS:
                    return dict(qualified=False,low=ls,high=hs,stats=dict(stats),scope_at=round(tau*s.dt,3))
                if tau==62 and dt==.008:
                    pp=p+.003*v+.5*.003**2*apply
                    at_use={i:float(np.linalg.norm(pp[i]-start[i])) for i in edge}
                p[vertices]+=dt*v[vertices]+.5*dt**2*apply[vertices];v+=dt*apply
        # Charge old replies after the last control slice, same native account
        # and endpoints. These were reserved by each gate before sending.
        for stamp,i,j in zip(('.641','.642'),edge,reversed(edge)):
            report=bytes((30,i))+b'e'*(actual_old-2)
            a,b,got,nt,nr=rb.send(stamp,NAME[i],NAME[j],report)
            if got:
                assert a and b and got==report
                stats['old']+=1
            else:
                assert reserved<actual_old # only the deliberately stale reservation control
                stats['old_owed']+=1
        for stamp,i,j in zip(('.651','.652'),edge,reversed(edge)):
            if at_use[i]>=BORDER:
                report=bytes((79,i))
                a,b,got,nt,nr=rb.send(stamp,NAME[i],NAME[j],report)
                if got:stats['motion']+=1
                else:stats['motion_owed']+=1
        assert rb.send('.660','P','Side',b'S')[2]==b'S'
        stats['independent']=2
    return dict(qualified=True,low=round(float(ls),8),high=round(float(hs),8),stats=dict(stats),
                move={k:round(v,8) for k,v in at_use.items()},full_rounds=prefix,
                max_same_state_input_error=round(max_relative_error,8))

def main():
    opts=argparse.ArgumentParser()
    opts.add_argument('--pilot',action='store_true')
    opts.add_argument('--amend',action='store_true')
    a=opts.parse_args(sys.argv[2:])
    for dim in (2,3):
        s,c,r=setup(dim)
        for req in s.leave_requests:
            k,_,e=cuts(dim,s,r,req)
            live,_,old=opportunity(s,r,k,req.robot)
            deg=Counter(i for a in old|{e} for i in a)
            limit=max(64*deg[i]*(dim+2)+(RESERVE+2 if i in e else 0) for i in live)
            if a.amend:
              for body in ('still','coast'):
                for change,actual,reserved,extra in [('low-realization',48,51,0),('high-realization',51,51,0),
                                                      ('unqualified',51,48,0),('one-byte',51,51,1),('headroom',51,51,3)]:
                    v=simulate(s,c,r,k,req.robot,e,body,'ok','fixed8',limit+extra,False,actual,reserved)
                    print(json.dumps(dict(dim=dim,k=k,dead=int(req.robot),e=list(map(int,e)),change=change,
                        body=body,limit=limit+extra,nominal=limit,actual_old=actual,reserved=reserved,result=v),sort_keys=True),flush=True)
              continue
            for budget in (limit,) if a.pilot else (limit-3,limit,limit+64*max(deg.values())*dim):
                for codec in ('fixed8','float16','float32'):
                  for body in (('still',) if a.pilot else ('still','coast')):
                   for regime,loss in ((('ok',False),) if a.pilot else (('ok',False),('unaffected',False),('affected',False),('ok',True))):
                    v=simulate(s,c,r,k,req.robot,e,body,regime,codec,budget,loss)
                    print(json.dumps(dict(dim=dim,k=k,dead=int(req.robot),e=list(map(int,e)),mode=regime,
                        loss=loss,codec=codec,body=body,limit=budget,nominal=limit,result=v),sort_keys=True),flush=True)
if __name__=='__main__':main()
