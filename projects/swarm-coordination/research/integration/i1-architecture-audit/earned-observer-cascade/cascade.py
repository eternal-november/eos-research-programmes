"""Held-in R2: native physical settlement changes the next evidence supplier."""
from dataclasses import dataclass
from itertools import product
import json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
from observation_cut import make,native,A,D,freeze

CAM,AL,AR,BL,BR,X1L,X1R,X2L,X2R,SIDE=range(10)
FIRST=(AL,AR)
SECOND=(BL,BR)
XS=(3,7)
HOME=(5,6)
END={'prepared':(5,5),'parked':(6,6)}
WORLDS=tuple(product((0,1),repeat=2))
STAGE={'prepared':(A.FORWARD,A.NOOP),'parked':(A.RIGHT,A.FORWARD)}

@dataclass(frozen=True)
class Frame:
    actor:int
    epoch:int
    tick:int
    payload:str

def frame(w,actor,epoch):
    return Frame(actor,epoch,w._cur_steps,
          json.dumps(freeze(w._make_obs(w.agents[actor])),sort_keys=True))

def admits(f,actor,epoch,tick):
    return f is not None and (f.actor,f.epoch,f.tick)==(actor,epoch,tick)

def at(w,i):
    o=w.agents[i]
    return (o.x,o.y)

def pulse(w,issued):
    a=[A.NOOP]*w.n_agents
    for k,v in issued.items():
        a[k]=v
    before=w._cur_steps
    obs,reward,term,trunc,info=native.step(w,a)
    assert not term and not trunc and not info and reward==[0.0]*w.n_agents
    assert w._cur_steps==before+1
    assert len({at(w,i) for i in range(w.n_agents)})==w.n_agents
    return obs

def first_view(path,b1):
    w=make(11,2,HOME,D.UP,'dict-absolute',False)
    native.Agent.counter=0
    roster=((5,6,D.UP),(3,4,D.UP),(7,4,D.UP),(3,2,D.UP),
            (7,2,D.UP),(2,3,D.RIGHT),(8,3,D.LEFT),(2,1,D.RIGHT),
            (8,1,D.LEFT),(1,8,D.RIGHT))
    w.agents=[native.Agent(x,y,d,0) for x,y,d in roster]
    w.n_agents=len(roster)
    w._recalc_grid()
    for a in STAGE[path]:
        pulse(w,{CAM:a})
    assert w._cur_steps==2 and at(w,CAM)==END[path]!=HOME
    obs=pulse(w,{X1L+b1:A.FORWARD})
    assert w._cur_steps==3 and at(w,X1L+b1)==(XS[b1],3)
    out=frame(w,CAM,2)
    assert json.loads(out.payload)==freeze(obs[CAM])
    return w,out

def paid_at(w,targets,row):
    hits=tuple(i for i,actor in enumerate(targets) if at(w,actor)==(XS[i],row))
    assert len(hits)<=1
    return None if not hits else hits[0]

def choice1(f):
    if not admits(f,CAM,2,3):
        return None
    z=json.loads(f.payload)
    if z['self']['location']['values']!=[5,5]:
        return None
    marks=tuple(bool(z['sensors'][i]['has_agent'][0]) for i in (0,4))
    return 1 if marks==(True,False) else 0 if marks==(False,True) else None

def pulse_first(w,a):
    commands={SIDE:A.FORWARD}
    if a is not None:commands[FIRST[a]]=A.FORWARD
    pulse(w,commands)
    assert at(w,SIDE)==(2,8)
    # New read authority follows the actual paid movement, not the issued
    # request. A refused input cannot manufacture a producer.
    return paid_at(w,FIRST,3)

def second_view(w,b2,receipt,scope):
    obs=pulse(w,{X2L+b2:A.FORWARD})
    assert w._cur_steps==5 and at(w,X2L+b2)==(XS[b2],1)
    if receipt is None:
        return None
    supplier={'earned':FIRST[receipt],
              'old-center':CAM,
              'static-left':AL,
              'stationary-right':BR}[scope]
    f=frame(w,supplier,3)
    assert json.loads(f.payload)==freeze(obs[supplier])
    return f

def choice2(f,receipt,scope):
    if receipt is None:
        return None
    who={'earned':FIRST[receipt],'old-center':CAM,
         'static-left':AL,'stationary-right':BR}[scope]
    if not admits(f,who,3,5):
        return None
    z=json.loads(f.payload)
    x,y=z['self']['location']['values']
    if scope=='stationary-right':
        assert (x,y)==(7,2)
        # B-right has its own fresh view under the stronger grant.
        occupied=bool(z['sensors'][7]['has_agent'][0])
        return 0 if occupied else 1
    if (x,y) not in ((3,3),(7,3)):
        return None
    side=0 if x==3 else 1
    near=bool(z['sensors'][2]['has_agent'][0])
    return 1-side if near else side

def pulse_second(w,a):
    commands={SIDE:A.FORWARD}
    if a is not None:commands[SECOND[a]]=A.FORWARD
    pulse(w,commands)
    assert at(w,SIDE)==(3,8) and w._cur_steps==6
    return paid_at(w,SECOND,1)

def native_outcome(path,scope,b1,b2,a1,a2):
    w,f=first_view(path,b1)
    mid=pulse_first(w,a1)
    q=second_view(w,b2,mid,scope)
    done=pulse_second(w,a2)
    assert paid_at(w,FIRST,3)==mid
    return f,mid,q,done

def exact(path,scope):
    # Independently enumerate the full allowed finite controller. Group
    # worlds by actual native view; remember the earlier local input and
    # the qualified payment of the first move. The solver never shares
    # the author's hidden blockage directly with either decision.
    groups={}
    for h in WORLDS:
        _,f=first_view(path,h[0])
        groups.setdefault(f,set()).add(h)
    policies={}
    for f,hs in groups.items():
        local=None
        for a in (0,1):
            leaves={}
            for b1,b2 in hs:
                _,mid,q,_=native_outcome(path,scope,b1,b2,a,None)
                if mid is None:break
                may=set()
                for a2 in (0,1):
                    f2,mid2,q2,end=native_outcome(path,scope,b1,b2,a,a2)
                    assert (f2,mid2,q2)==(f,mid,q)
                    if end is not None:may.add(a2)
                assert len(may)==1
                k=(mid,q)
                if k in leaves:leaves[k]&=may
                else:leaves[k]=may
            else:
                if all(leaves.values()):
                    local=(a,{k:min(v) for k,v in leaves.items()})
                    break
        if local is None:return None
        policies[f]=local
    return policies

def check(path,scope):
    result=exact(path,scope)
    count=0
    for b1,b2 in WORLDS:
        w,f=first_view(path,b1)
        a=choice1(f)
        mid=pulse_first(w,a)
        q=second_view(w,b2,mid,scope)
        y=choice2(q,mid,scope)
        end=pulse_second(w,y)
        assert paid_at(w,FIRST,3)==mid
        if end is not None:
            assert mid==a and end==y
            count+=1
        if result is not None:
            ref,tree=result[f]
            assert ref==a and tree[mid,q]==y and end==y
    if path=='parked' or scope=='old-center':
        assert count==0 and result is None
    elif scope=='static-left':
        assert count==2 and result is None
    else:
        assert count==4 and result is not None
    return count

def source_witnesses():
    # Keep the first paid action and its whole observed prefix exactly
    # the same. In the fixed-left version that leaves the later pair
    # indistinguishable even for a table with perfect permitted memory.
    for s in ('old-center','static-left'):
        rows=[]
        for b2 in (0,1):
            winners=[]
            for a2 in (0,1):
                f,r,q,out=native_outcome('prepared',s,0,b2,1,a2)
                if out is not None:winners.append(a2)
            assert len(winners)==1 and r==1
            rows.append(((f,r,q),winners[0]))
        assert rows[0][0]==rows[1][0] and rows[0][1]!=rows[1][1]
    for b1,b2 in WORLDS:
        w,f=first_view('prepared',b1)
        assert pulse_first(w,b1) is None # attempted against the blocker
        assert second_view(w,b2,None,'earned') is None
        assert pulse_second(w,None) is None
    print('Two actual paired traces refute each stale-supplier class; refusal creates no new producer.')

if __name__=='__main__':
    for path,scope in (('prepared','earned'),('parked','earned'),
                       ('prepared','old-center'),('prepared','static-left'),
                       ('prepared','stationary-right')):
        print(path,scope,check(path,scope),'of',len(WORLDS))
    print('An actual first settlement installs the useful second producer; a fixed old or fixed left producer is not robust.')
    source_witnesses()
    print('The independent carrier advances twice in every source run; equal-access direct policy ties.')
