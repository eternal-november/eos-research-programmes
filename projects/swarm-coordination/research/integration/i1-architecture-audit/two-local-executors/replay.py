"""Held-in local choice, in-flight accounting, and source-effect comparison."""
from pathlib import Path
from subprocess import run
from functools import lru_cache
from itertools import product
import sqlite3,sys
from solve import orient
from cover import Blocked, RouteTime, deadline_profile, project_windows
src=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(src))
import isolated
import numpy as np
n=isolated.load_native(src/'native_source.py')
A=n.Action
HERE=Path(__file__).resolve().parent

VIEWS=((0,0),(1,0),(1,1),(0,1))
goals=((2,0),(2,2))
def plant(h):
    w=isolated.make(n,False)
    w.shelfs=[];w.goals=[];w.request_queue=[]
    n.Agent.counter=0
    p=n.Direction.RIGHT
    w.agents=[n.Agent(1,0,p,0),n.Agent(1,2,p,0),n.Agent(3,4,p,0)]
    # One grounding motion option may be occupied by a stationary robot.
    if h not in (1,3):
        j=1 if h==0 else 0
        w.agents.append(n.Agent(*goals[j],p,0))
    # Independent local marker observations from the selected native
    # grid, not a shared hidden history identifier. Layouts are held in.
    a,b=VIEWS[h]
    w.agents.extend((n.Agent(0,a,p,0),n.Agent(0,2+b,p,0)))
    w.n_agents=len(w.agents)
    w._recalc_grid()
    return w
def local(w,i):
    return int(bool(w.grid[0,2*i+1,0]))

def possible(w,i):
    x,y=goals[i]
    return not w.grid[0,y,x]
eligible=tuple(sum(int(possible(plant(h),i))<<i for i in range(2)) for h in range(3))
assert eligible==(1,3,2)
rows=tuple((local(plant(h),0),local(plant(h),1),e) for h,e in enumerate(eligible))
assert tuple((a,b) for a,b,e in rows)==VIEWS[:3]
refined=tuple(((a,bool(e&1)),b,e) for a,b,e in rows)
assert orient(rows) is None and orient(refined) is not None

@lru_cache(None)
def wire(cap, events):
    data=f'{cap} {len(events)} '+' '.join(f'{t} {ok} {who} {msg}' for t,ok,who,msg in events)+'\n'
    out=run([str(HERE/'wire')],input=data,text=True,capture_output=True,check=True).stdout.split()
    assert len(out)==len(events)
    return tuple(out)
def actual_effect(h, ordered, exclusion):
    w=plant(h)
    if exclusion:
        # Strong effect owner: availability locally known; atomic first
        # eligible claim prevents two moves. A received but rejected
        # request remains a real wire charge.
        with sqlite3.connect(':memory:') as d:
            d.execute('create table claim (duty text primary key)')
            chosen=[]
            for i in ordered:
                if possible(w,i) and d.execute('insert or ignore into claim values(?)',('prior',)).rowcount:
                    chosen.append(i)
        ordered=chosen
    req=[A.NOOP.value]*w.n_agents
    for i in ordered:req[i]=A.FORWARD.value
    req[2]=A.FORWARD.value # separately owed physical action
    n.step(w,req)
    assert (w.agents[2].x,w.agents[2].y)==(4,4)
    return tuple(i for i in (0,1) if (w.agents[i].x,w.agents[i].y)==goals[i])

def run_trial(cap,h,order,side_first,cue,f,exclusion):
    w=plant(h)
    a,b=local(w,0),local(w,1)
    events=[]
    if cue!='none':
        # A distinct sensing owner reads actual occupancy of the first
        # target; the receiver's timely data is a one-byte allow bit.
        # Aliased cue costs the same but preserves the bad equivalence.
        s=str(int(possible(plant(h),0))) if cue=='qualified' else '1'
        ev=(0,1,'Q',s)
        events.append(ev)
        v=wire(cap,(ev,))[0]
        assert v=='Q:'+s
        a=(a,bool(int(v[-1])))
    if side_first:events.append((1,1,'Q','ss'))
    sends=(f.get((0,a),0),f.get((1,b),0))
    for i in order:
        if sends[i]:events.append((2,1,'P' if not i else 'Q','aa' if not i else 'bb'))
    if not side_first:events.append((3,1,'Q','ss'))
    observed=wire(cap,tuple(events))
    if cue!='none':assert observed[0]==v
    ordered=tuple(0 if r=='P:aa' else 1 for r in observed if r in ('P:aa','Q:bb'))
    moved=actual_effect(h,ordered,exclusion)
    assert all(possible(plant(h),i) for i in moved)
    return (moved,'Q:ss' in observed,len(ordered))

def maps(cue):
    left=tuple(sorted({((a,bool(e&1)) if cue=='qualified' else (a,True) if cue=='aliased' else a)
                       for a,b,e in rows}))
    keys=tuple((0,a) for a in left)+((1,0),(1,1))
    for bits in product((0,1),repeat=len(keys)):
        yield dict(zip(keys,bits))
def ref(cap,orders,side_first,cue,effect):
    # Joint evaluator of all implementable decentralized lookup tables.
    # It does not send the two actors each other's hidden observations.
    for f in maps(cue):
        trace=[run_trial(cap,h,o,side_first,cue,f,effect) for h,o in product(range(3),orders)]
        if all(len(m)==1 and side for m,side,ct in trace):return f
    return None

def main():
    solve=orient(refined)
    orders=((0,1),(1,0))
    for h,o in product(range(3),orders):
        res=run_trial(5,h,o,False,'qualified',solve,False)
        assert res[0]==((0,) if h<2 else (1,)) and res[1] and res[2]==1
    # Use the existing bounded service certificate only after local
    # execution is installed; raw route feasibility isn't local policy.
    population=tuple(product(range(3),orders))
    def stage(history):
        h,o=history
        w=plant(h)
        a,b=local(w,0),local(w,1)
        # Primitive source conditions: qualified cue from current target,
        # installed decisions, available target, and reserved 1+2+2 debit.
        # No occurrence, motion result, or settlement flag in this mask.
        q=possible(plant(h),0)
        f=(solve[0,(a,q)],solve[1,b])
        assert sum(f)==1 and 1+2*sum(f)+2<=5
        yield history, {name for i,name in enumerate(('A','B'))
                  if not (f[i] and possible(plant(h),i))}
    masks=project_windows(population,[stage])
    bound,choices=deadline_profile([RouteTime(frozenset({name}),2) for name in ('A','B')],masks)
    assert bound==2 and set(choices)=={frozenset({'A'}),frozenset({'B'})}
    def stop(w):
        yield w,('A','B')
    try:
        deadline_profile([RouteTime(frozenset({name}),2) for name in ('A','B')],
                         project_windows(population,[stop]))
    except Blocked as e:
        assert e.mask==frozenset({'A','B'})
    else:raise AssertionError('unclassified earlier stop accepted')
    print('Existing bounded settlement cover certifies the installed native branches, and fails an admitted forced stall')
    for mutex in (False,True):
        for cap in (3,4):
            for priority,c in product((False,True),('none','qualified','aliased')):
                assert ref(cap,orders,priority,c,mutex) is None
        assert ref(5,orders,False,'none',mutex) is None
        assert ref(5,orders,True,'none',mutex) is None
        assert ref(5,orders,False,'aliased',mutex) is None
        assert ref(5,orders,False,'qualified',mutex) is not None
        # Stronger scheduling can do even better, but changes the order law.
        assert ref(4,((1,0),),True,'none',mutex) is not None
        # At an ample budget the source-owned mutex is not needed in this
        # three-history witness: guarded redundant issue can suffice.
        assert ref(6,orders,False,'none',mutex) is not None
    x={(0,0):1,(0,1):1,(1,0):1,(1,1):1}
    assert run_trial(6,1,(0,1),False,'none',x,False)[0]==(0,1)
    assert run_trial(6,1,(0,1),False,'none',x,True)[0]==(0,)
    # A genuine added pair changes the dependence without changing
    # either view alphabet or either executor's set of native capabilities.
    # Its supplied bit says A is physically capable, just as on edge a0,b0.
    assert possible(plant(3),0) and possible(plant(3),1)
    assert orient(refined+(((0,True),1,3),)) is None
    assert run_trial(5,3,(0,1),False,'qualified',solve,False)==((0,1),False,2)
    print('A genuinely added paired view invalidates the formerly sufficient cue despite unchanged individual alphabets')
    print('All six matched native histories/orders preserve one actual move and side service with a qualified bit at cap 5')
    print('No cue or aliased cue: no safe strong enumeration at cap 5 with either order, even with shared exclusion')
    print('Cap 6 admits guarded redundant issue. Fixed B-first with side reservation also works at cap 4.')
    print('Source-owned exclusion prevents a physical duplicate; it does not remove already delivered bytes.')
if __name__=='__main__':main()
