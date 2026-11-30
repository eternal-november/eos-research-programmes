"""Validate native receipts, scored motion and source effects, not just a plan result."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from copy import deepcopy
from functools import lru_cache
import sys,subprocess
ROOT=Path(__file__).resolve().parent
sys.path[:0]=[str(ROOT/'parent'/'maze'),str(ROOT/'parent')]
import world as w
import bound_cue as bound
import flag
from radio_io import Radio

A=(0,0);B=(2,6);P=(2,0)
FIRST=(A,(1,0),P)
PANELS=(((0,0),(0,1)),((0,0),(1,0)))
def capture(kind,args):
    mod=flag if kind=='flag' else bound
    old={};track={'paths':[],'act':[],'qual':[],'proposal':[],'time':[]}
    def record(field,x):
        track['time'].append((field,len(track[field])));track[field].append(x)
    def broker(fn,*a,**k):
        native=fn(*a,**k); send=native.send
        def watched(*c,**d):
            out=send(*c,**d);track['time'].append(('wire',len(native.tape)-1));return out
        native.send=watched
        return native
    def wrap(name,fn):
        orig=getattr(mod,name);old[name]=orig
        setattr(mod,name,lambda *a,**k:fn(orig,*a,**k))
    def path(fn,p,q,mask):
        z=fn(p,q,mask)
        record('paths',tuple(z));return z
    def mount(fn,argv,*a,**k):
        x=fn(argv,*a,**k)
        if kind=='flag':
            record('act',((argv[-2],int(argv[-1]))))
        elif argv[-1]!='withdraw':
            record('act',(('panel',int(x))))
        else:record('act',(('withdraw',x.strip())))
        return x
    def sense(fn,db):
        ans=fn(db);record('qual',ans);return ans
    def select(fn,*a,**k):
        ans=fn(*a,**k)
        record('proposal',(a[2] if kind=='flag' else a[1],ans))
        return ans
    try:
        wrap('Radio',broker);wrap('path',path);wrap('check_output',mount)
        if kind=='flag':
            def panel(fn,db):
                ans=fn(db);record('act',('panel',ans));return ans
            wrap('install',panel)
        wrap('report' if kind=='flag' else 'acceptance',
             sense if kind=='flag' else lambda fn,db,msg:sense_bound(fn,db,msg,record))
        wrap('shortest_finish' if kind=='flag' else 'choose',select)
        z=mod.run(*args,False)
        track['value']=z[:-1];track['wire']=z[-1];track['kind']=kind
        return track
    finally:
        for n,o in old.items():setattr(mod,n,o)

def sense_bound(fn,db,msg,record):
    x=fn(db,msg);record('qual',x);return x

def row(instr):
    a,b,c,p,fade,d=instr.split()
    return F(a),b,c,bytes.fromhex(p),bool(int(fade)),d

def physical_radio(wire,cold=True):
    t=F(-1);ex=[]
    n=Radio(1) if cold else None
    try:
        for cmd,out in wire:
            when,u,v,p,off,dst=row(cmd)
            assert when>t;t=when
            if n:assert out==n.send(cmd.split()[0],u,v,p,off,dst)
            assert (out[2] is None or out[2]==p)
            ex.append((when,u,dst,p,out[2]))
    finally:
        if n:n.close()
    return tuple(ex)

def happened(wire,t,src,sink,data=None):
    return [got for i,u,v,p,got in wire if (i,u,v)==(t,src,sink) and (data is None or p==data)]

def actual(wire,t,src,sink,p):
    assert happened(wire,t,src,sink,p)==[p]

def swept(path,start,goal,scene):
    assert path and path[0]==start and path[-1]==goal and B not in path
    for u,v in zip(path,path[1:]):
        assert u in w.nodes and v in w.nodes and sum(abs(x-y) for x,y in zip(u,v))==1
        assert not w.block(u,v,scene,w.R)

def flag_geometry(mode,mount,sense):
    if mount=='off':return None,()
    reference=w.xy(P)
    locations=[tuple((a+b)/2 for a,b in zip(reference,w.xy(q))) for q in ((3,0),(1,0))]
    x,y=locations[mode];eps=F(1,20);box=("marker",(x-eps,x+eps,y-eps,y+eps))
    physical=(box,) if mount=='ground' else ()
    old=w.Z
    try:
        if mount=='raised':w.Z=F(3,4)
        sense_walls=w.load()
    finally:w.Z=old
    tags=[w.ray(P,p,sense_walls+(box,))[1] for p in locations]
    visible=[j for j,t in enumerate(tags) if t=="marker"]
    assert len(visible)==1 and sense==visible[0]
    return visible[0],physical

@lru_cache(maxsize=None)
def graph(scene):return w.graph(scene)

def scored(tape,case,cold=True):
    kind=tape['kind'];paths=tape['paths'];prop=tape['proposal'];acts=tape['act']
    events=tape['time'];index={e:i for i,e in enumerate(events)}
    assert len(events)==len(index) and set(index)=={(k,j) for k in ('wire','paths','act','qual','proposal') for j in range(len(tape[k]))}
    for k in ('wire','paths','act','qual','proposal'):
        stamps=[index[k,j] for j in range(len(tape[k]))]
        assert all(u<v for u,v in zip(stamps,stamps[1:]))
    wire=physical_radio(tape['wire'],cold)
    def wire_cut(t,src,dst):
        (i,)=tuple(j for j,(x,u,v,_,_) in enumerate(wire) if (x,u,v)==(t,src,dst))
        return index['wire',i]
    actual(wire,F(1,8),'A','J',b'Q')
    actual(wire,F(38),'Side','Far',b'G')
    assert not any(u=='B' and p==b'K' and got is None for _,u,_,p,got in wire)
    applied=[a for a in acts if a[0]=='panel']
    other=[a for a in acts if a[0]!='panel']
    if kind=='flag':
        world,told,remove=case
        actual(wire,F(5,4),'P','J',b'H')
        assert len(other) in (1,2) and other[0][1]==world
        mount=other[0][0];assert mount in (told,'off')
        assert len(tape['qual'])==1
        sensed=tape['qual'][0]
        assert index['act',0]<index['qual',0]
        if prop:assert index['qual',0]<index['proposal',0]
        q,blocking=flag_geometry(world,mount,sensed)
        assert q==sensed
        swept(FIRST,A,P,w.walls)
        if len(other)==2:
            assert other[1]==('off',world) and mount=='ground' and remove
            assert len(prop)==2 and prop[0]==(2,None)
            assert index['proposal',0]<index['act',1]<index['proposal',1]
            scene=w.walls;decision=3
        else:scene=w.walls+blocking;decision=2
        assert (not prop and q is None) or prop[-1][0]==decision
        plan=prop[-1][1] if prop else None
        if plan is not None:
            assert q in (0,1) and len(paths)==2
            e,cut,_=plan
        else:
            assert len(paths)==1
            swept(paths[0],P,A,scene)
            assert decision+len(paths[0])-1<=33
        limit=33
    else:
        world,limit,policy,shared,spare=case
        assert happened(wire,F(5,4),'P','J',b'H')==([b'H'] if spare else [None])
        scene=w.walls
        if not spare:
            assert not paths and not prop and not acts and not tape['qual']
            assert sum(p==b'K' for _,_,_,p,_ in wire)==0
            return (False,0)
        swept(FIRST,A,P,w.walls);decision=2
        assert len(prop)==1 and prop[0][0]==decision
        plan=prop[0][1]
        if policy=='late':
            assert not tape['qual']
            assert index['proposal',0]<wire_cut(F(9,2),'C','J')
            q=None
        else:
            early=happened(wire,F(7,2),'C','J')
            assert len(early)==1
            expected=int(early[0]) if early[0] in (b'0',b'1') else None
            assert tape['qual']==[expected]
            q=expected
            assert wire_cut(F(7,2),'C','J')<index['qual',0]<index['proposal',0]
            if expected is not None:assert ('withdraw','held') in acts and expected==world
        if plan is None:
            assert not paths
            swept(((2,0),(1,0),A),P,A,scene)
        else:
            e,cut,_=plan;assert len(paths)==2 and ('panel',world) in acts
    if plan is None:
        assert not any(p==b'K' for _,_,_,p,_ in wire) and not applied
        return False,0
    e,cut,p=plan
    assert applied==[('panel',world)] and acts[-1]==applied[0]
    assert cut==decision+len(paths[0])-1 and cut+1<=17
    assert sum((i-j)**2 for i,j in zip(w.xy(p),w.xy(B)))<=25
    assert p not in (A,B) and not w.block(p,B,w.walls,F(0))
    swept(paths[0],P,p,scene)
    # Even a successful realized tail cannot justify a precontact choice
    # that stranded another still-possible world. Validate every still
    # possible tail using independent BFS over inflated geometry.
    for m in range(2) if q is None else (q,):
        g=graph(scene+(w.panel(PANELS[m]),))
        seen={p};frontier={p};dist=0
        while A not in seen and cut+1+dist<e:
            frontier={x for y in frontier for x in g[y] if x!=B}-seen
            if not frontier:break
            seen|=frontier;dist+=1
        assert A in seen and cut+1+dist<=e,"uncertified possible tail at original decision"
    # A paid proposal is not the effect: actual ACK precedes applied panel.
    actual(wire,F(cut)+F(13,8),'J','B',b'Q')
    actual(wire,F(cut)+F(21,8),'B','J',b'K')
    assert index['proposal',len(prop)-1]<index['paths',0]<wire_cut(F(cut)+F(13,8),'J','B')
    assert wire_cut(F(cut)+F(21,8),'B','J')<index['act',len(acts)-1]<index['paths',1]<wire_cut(F(38),'Side','Far')
    tail_scene=scene+(w.panel(PANELS[world]),)
    swept(paths[1],p,A,tail_scene)
    final=cut+len(paths[1]);assert final<=e<=limit
    return True,final

def expected(tape):
    t=tape['value']
    return (bool(t[1] if tape['kind']=='bound' else t[2]),t[1] if tape['kind']=='bound' else t[2])

def fails(tape,case,cold=False):
    try:scored(tape,case,cold)
    except (AssertionError,ValueError,IndexError):return
    raise AssertionError("invalid trace credited")

def main():
    inp={
      'flag':list(product(range(2),('raised','ground','off'),range(2))),
      'bound':list(product(range(2),(33,35),('valid','late','stale','lost'),range(2),range(2)))
    }
    negative=0;total=0
    for tag,cs in inp.items():
        for case in cs:
            t=capture(tag,case);ans=scored(t,case);assert ans==expected(t)
            total+=1
            # The same quoted finish cannot make the old path or pending
            # report history independent of the actual qualified outcomes.
            if ans[0]:
                a=deepcopy(t)
                a['wire']=tuple((c,(v[0],0,None,v[3],v[4])) if row(c)[3]==b'K' else (c,v) for c,v in a['wire'])
                fails(a,case);negative+=1
                a=deepcopy(t)
                body=list(a['paths'][-1]);body.insert(1,body[0]);a['paths'][-1]=tuple(body)
                fails(a,case);negative+=1
                a=deepcopy(t)
                p=a['time'].index(('act',len(a['act'])-1))
                a['time'].pop(p)
                k=next(j for j,(c,_) in enumerate(a['wire']) if row(c)[3]==b'K')
                a['time'].insert(a['time'].index(('wire',k)),('act',len(a['act'])-1))
                fails(a,case);negative+=1
                if tag=='flag' and case[1]=='raised':
                    a=deepcopy(t)
                    a['act'][0]=('ground',a['act'][0][1])
                    fails(a,case);negative+=1
            if tag=='bound' and case[2]=='late' and case[-1] and case[1]==33:
                a=deepcopy(t);a['qual']=[case[0]]
                fails(a,case);negative+=1
    for world in range(2):
        a=(world,33,'valid',0,1);b=(world,33,'late',0,1)
        early=capture('bound',a);late=capture('bound',b)
        # Substitute an actually delivered late packet into a completed
        # early run. Keep the swept final route, all other native outputs,
        # actual final claim, and old independently delivered diagnostic.
        keep=[(r,v) for r,v in early['wire'] if not (row(r)[1]=='C' and row(r)[2]=='J')]
        late_packet=[(r,v) for r,v in late['wire'] if row(r)[1]=='C' and row(r)[2]=='J']
        assert len(late_packet)==1 and late_packet[0][1][2]==bytes([48+world])
        early['wire']=tuple(sorted(keep+late_packet,key=lambda z:row(z[0])[0]))
        early['qual']=[];early['act']=[z for z in early['act'] if z[0]!='withdraw']
        # Preserve the genuine earlier proposal position, but move the
        # only physical cue event after it. Remove inapplicable lease events.
        time=[(k,j) for k,j in early['time'] if k!='qual' and (k,j)!=('act',0)]
        pos=next(j for j,(r,_) in enumerate(early['wire']) if row(r)[1]=='C' and row(r)[2]=='J')
        time.remove(('wire',pos));time.insert(time.index(('proposal',0))+1,('wire',pos))
        early['time']=[('act',0) if k=='act' else (k,j) for k,j in time]
        try:scored(early,b,True)
        except AssertionError as e:assert str(e)=="uncertified possible tail at original decision"
        else:raise AssertionError("future information certified the original choice")
        negative+=1
    print(total,'native causal tapes independently scored and radio reexecuted')
    print(negative,'same-claim mutations rejected before credit')
    print('qualified earlier observation, actual ACK, active obstacle and protected return are separately enforced')
if __name__=='__main__':main()
