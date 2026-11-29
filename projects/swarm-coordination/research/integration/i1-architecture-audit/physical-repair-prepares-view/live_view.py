"""A lawful physical move changes the next role's native observation port."""
from dataclasses import dataclass
from itertools import product
import json
from pathlib import Path
import sys

sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
from observation_cut import make,native,A,D,freeze

CAM,L,R,NL,NR,SIDE=range(6)
TARGET=((2,1),(4,1))
START=(3,3)
PATHS={'instrumented':(A.FORWARD,A.NOOP),'parking':(A.RIGHT,A.FORWARD)}
POST={'instrumented':(3,2),'parking':(4,3)}
OPTIONS=(L,R)
DEADLINE=4 # includes one source-only fault pulse but no extra decision
BEFORE=1
AFTER=2

@dataclass(frozen=True)
class Frame:
    epoch:int
    cut:int
    carrier:int
    raw:str

def take_frame(w,epoch,carrier=CAM):
    return Frame(epoch,w._cur_steps,carrier,
                 json.dumps(freeze(w._make_obs(w.agents[carrier])),sort_keys=True))

def qualified(frame,epoch,cut,carrier=CAM):
    return (frame.raw if (frame.epoch,frame.cut,frame.carrier)==
                        (epoch,cut,carrier) else None)

def at(w,i):return (w.agents[i].x,w.agents[i].y)

def tick(w,dispatch):
    assert len(dispatch)==len(set(dispatch))
    act=[A.NOOP]*w.n_agents
    for who,do in dispatch.items():
        act[who]=do
    before=w._cur_steps
    out,reward,term,trunc,info=native.step(w,act)
    assert w._cur_steps==before+1
    assert reward==[0.0]*w.n_agents and not term and not trunc and not info
    assert len(set(at(w,i) for i in range(w.n_agents)))==w.n_agents
    return out

def ready(path,block):
    w=make(7,1,START,D.UP,'dict-absolute',False)
    native.Agent.counter=0
    w.agents=[native.Agent(x,y,d,0) for x,y,d in
              ((3,3,D.UP),(2,2,D.UP),(4,2,D.UP),(2,0,D.DOWN),
               (4,0,D.DOWN),(0,5,D.RIGHT))]
    w.n_agents=len(w.agents)
    w._recalc_grid()
    start=at(w,CAM)
    for move in PATHS[path]:
        tick(w,{CAM:move})
    assert w._cur_steps==2 and start==START
    assert at(w,CAM)==POST[path] and at(w,CAM)!=START
    assert [at(w,i) for i in (L,R,NL,NR,SIDE)]==[(2,2),(4,2),(2,0),(4,0),(0,5)]
    old=take_frame(w,BEFORE)
    # The second event executes a real primitive after the retained move.
    # No extra policy action can be taken during this source-only pulse.
    out=tick(w,{NL+block:A.FORWARD})
    assert at(w,NL+block)==TARGET[block] and w._cur_steps==3
    fresh=take_frame(w,AFTER)
    assert json.loads(fresh.raw)==freeze(out[CAM])
    return w,old,fresh

def select_from_sensor(view):
    # Installed interpretation for the instrumented position only.
    if view is None:return None
    payload=json.loads(view)
    if payload['self']['location']['values']!=[3,2]:return None
    top=payload['sensors'][:3] # both candidate target cells at dy=-1
    occupied=(bool(top[0]['has_agent'][0]),bool(top[2]['has_agent'][0]))
    return R if occupied==(True,False) else L if occupied==(False,True) else None

def act(w,actor,grant):
    # Propose the selected geometry-dependent motion only through the
    # current effect scope. An unqualified read is not a valid action.
    allowed=(L,R) if grant==AFTER else ()
    work={SIDE:A.FORWARD}
    if actor in allowed:
        work[actor]=A.FORWARD
    tick(w,work)
    assert at(w,SIDE)==(1,5)
    assert w._cur_steps==DEADLINE
    paid=tuple(a for a in OPTIONS if at(w,a)==TARGET[a-L])
    assert len(paid)<=1
    return paid

def solve(path,qual):
    # Independent exact robust decision: enumerate the actual permitted
    # moves inside each controller-visible equivalence cell.
    rows={}
    for block in (0,1):
        w,old,fresh=ready(path,block)
        obs=qualified(fresh if qual else old,AFTER,3)
        allowed=set()
        for a in OPTIONS:
            n,_,_=ready(path,block)
            if act(n,a,AFTER):
                allowed.add(a)
        assert len(allowed)==1
        if obs in rows:rows[obs].intersection_update(allowed)
        else:rows[obs]=allowed
    return None if any(not x for x in rows.values()) else {o:min(x) for o,x in rows.items()}

def main():
    split=blind=0
    for path,qual in product(PATHS,(False,True)):
        plan=solve(path,qual)
        winning=(path=='instrumented' and qual)
        assert (plan is not None)==winning
        views=[]
        for block in (0,1):
            w,old,fresh=ready(path,block)
            obs=qualified(fresh if qual else old,AFTER,3)
            views.append(obs)
            a=select_from_sensor(obs)
            if winning:
                assert a==plan[obs] and act(w,a,AFTER)==(a,)
                split+=1
            else:
                assert a is None and not act(w,a,AFTER)
                blind+=1
        assert (views[0]!=views[1])==winning
    for a in OPTIONS:
        w,old,fresh=ready('instrumented',a-L)
        assert qualified(old,AFTER,3) is None
        assert not act(w,select_from_sensor(qualified(fresh,AFTER,3)),BEFORE)
    # Removing the one-attempt limit really changes the result: the
    # native collision guard can reject the wrong one if both are sent.
    # This is an outside-interface control, not blame assigned to a planner.
    for block in (0,1):
        w,_,_=ready('parking',block)
        tick(w,{L:A.FORWARD,R:A.FORWARD,SIDE:A.FORWARD})
        assert at(w,OPTIONS[block])==(2+2*block,2)
        assert at(w,OPTIONS[1-block])==TARGET[1-block]
        assert at(w,SIDE)==(1,5)
    # A differently empowered successor can legally sample the left
    # carrier's native crop. This is another actual interface, not
    # evidence that the restricted receiver was allowed that crop.
    for block in (0,1):
        w,_,_=ready('parking',block)
        from_left=take_frame(w,AFTER,L)
        assert qualified(from_left,AFTER,3) is None
        raw=qualified(from_left,AFTER,3,L)
        west_occupied=bool(json.loads(raw)['sensors'][1]['has_agent'][0])
        wanted=R if west_occupied else L
        assert act(w,wanted,AFTER)==(wanted,)
    print(f'{split} positive native histories; {blind} safe unresolved controls; side work completes in all.')
    print('Both early repairs clear the old sensor bay in two source steps.')
    print('An expanded two-attempt menu bypasses the visual need in this exact blocker family.')
    print('A separately authorized view from the other carrier also suffices.')
    print('Only instrumented staging with a new-scope frame resolves the later gate choice; the equally informed direct selector ties.')

if __name__=='__main__':
    main()
