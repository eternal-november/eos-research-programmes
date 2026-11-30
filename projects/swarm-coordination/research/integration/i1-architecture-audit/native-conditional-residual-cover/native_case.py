"""Pinned native single-mover warehouse trace, qualified bounded support."""
from itertools import product
from pathlib import Path
from types import SimpleNamespace as NS

import numpy as np
from isolated import load_native
from conditional_cover import compile_cover, direct
from conflict_cover import collision_cover

N = load_native(Path(__file__).with_name("native_source.py"))
PREFIX = {"forward":N.Action.FORWARD, "hold":N.Action.NOOP}
A = {"west":1, "mid":2, "east":3}
B = {"cross":4}
SUPPORT = tuple(product(("LEFT","RIGHT"),(False,True)))

def make(bearing, shelf):
    N.Agent.counter=N.Shelf.counter=0
    poses = [(2,2,bearing),(1,1,"DOWN"),(2,1,"DOWN"),(3,1,"DOWN"),
             (2,3,"UP"),(4,0,"DOWN"),(1,3,"UP"),(3,3,"UP")]
    w=NS(grid_size=(5,5),msg_bits=0,n_agents=len(poses),
         agents=[N.Agent(x,y,N.Direction[d],0) for x,y,d in poses],
         grid=np.zeros((2,5,5),dtype=int),goals=[],
         highways=np.zeros((5,5),dtype=bool), shelfs=[N.Shelf(2,1)],
         request_queue=[],reward_type=N.RewardType.TWO_STAGE,
         _cur_steps=0,_cur_inactive_steps=0,max_steps=30,max_inactivity_steps=None,
         _make_obs=lambda a:(a.x,a.y),_get_info=lambda:{})
    w.agents[2].carrying_shelf=w.shelfs[0]
    if shelf:
        w.shelfs.append(N.Shelf(2,2))
    w._recalc_grid=lambda:N._recalc_grid(w)
    w._is_highway=lambda x,y:N._is_highway(w,x,y)
    w._recalc_grid()
    return w

def move(w, actor, action):
    actions=[N.Action.NOOP.value]*w.n_agents
    actions[actor]=action.value
    old=(w.agents[actor].x,w.agents[actor].y)
    seen=N.step(w,actions)[0][actor]
    assert len({(a.x,a.y) for a in w.agents})==w.n_agents
    return seen if seen!=old else None

def begin(first,bearing,shelf):
    w=make(bearing,shelf)
    moved=move(w,0,PREFIX[first])
    # A scoped observation adapter exports only this own pose at the cut.
    # The hidden shelf flag is not visible to the dispatcher.
    obs="unmoved" if moved is None else "parked-"+str(moved[0])
    return w,obs

def qualify():
    model={}
    for first in PREFIX:
        rows=[]
        for bearing,shelf in SUPPORT:
            _,obs=begin(first,bearing,shelf)
            choices={}
            for duty, commands in (("inspect-entry",A),("cross-entry",B)):
                legal={}
                for symbol,actor in commands.items():
                    w,same=begin(first,bearing,shelf)
                    assert same==obs
                    position=move(w,actor,N.Action.FORWARD)
                    if position is not None:
                        legal[symbol]=position
                choices[duty]=legal
            rows.append({"observation":obs,"choices":choices})
        model[first]=rows
    return model

def score(first, chosen, initial, disclosure, blind_mid=False):
    w,obs=begin(first,*initial)
    grant=obs if disclosure else None
    a=None
    if grant is not None and grant in chosen:
        a=chosen[grant]["inspect-entry"]
    if blind_mid:
        a="mid"
    inspect=move(w,A[a],N.Action.FORWARD) if a else move(w,2,N.Action.NOOP)
    assert w._cur_steps==2
    cross=move(w,B["cross"],N.Action.FORWARD)
    assert w._cur_steps==3
    aside=move(w,5,N.Action.FORWARD)
    assert w._cur_steps==4 and aside==(4,1)
    assert cross in (None,(2,2))
    assert inspect in (None,(1,2),(2,2),(3,2))
    return inspect,cross,aside

def adverse(policy):
    # This later entry is not in the stable occupancy guarantee. Equalize
    # the native clock between arms: independent traffic, not a retiming,
    # changes whether the already qualified plan can still take effect.
    for bearing,shelf in SUPPORT:
        out=[]
        for new_entry in (False,True):
            w,obs=begin("forward",bearing,shelf)
            chosen=policy[obs]["inspect-entry"]
            gate=6 if changed_slot(chosen)==(1,2) else 7
            gate_moved=move(w,gate,N.Action.FORWARD if new_entry else N.Action.NOOP)
            assert w._cur_steps==2
            assert gate_moved==(changed_slot(chosen) if new_entry else None)
            assert (w.agents[0].x,w.agents[0].y)==((1,2) if bearing=="LEFT" else (3,2))
            entered=move(w,A[chosen],N.Action.FORWARD)
            assert move(w,B["cross"],N.Action.FORWARD)==(2,2)
            assert move(w,5,N.Action.FORWARD)==(4,1) and w._cur_steps==5
            out.append(entered)
        assert out==[changed_slot(chosen),None]
    print("A real later entry invalidates the old capacity guarantee despite the same repair pose and clock")

def changed_slot(symbol):
    return {"west":(1,2),"east":(3,2)}[symbol]

def main():
    model=qualify()
    first,policy=compile_cover(model,solve=collision_cover)
    assert direct(model)==(first,policy)
    assert first=="forward"
    assert direct(model,adaptive=False) is None
    assert compile_cover({"hold":model["hold"]},solve=collision_cover) is None
    assert direct({"forward":[dict(r,observation="missing") for r in model["forward"]]}) is None
    # Independently run the native joint suffix for every alphabet tuple
    # and compare with the derived same-row collision rule. This tests the
    # qualification assumption explicitly, not against the factored solver.
    paired=0
    for p,rows in model.items():
        for initial,row in zip(SUPPORT,rows):
            for x,y in product(A,B):
                maps=row["choices"]
                predicted=(x in maps["inspect-entry"] and y in maps["cross-entry"] and
                           maps["inspect-entry"][x]!=maps["cross-entry"][y])
                i,c,_=score(p,{row["observation"]:{"inspect-entry":x}},initial,True)
                assert predicted==bool(i and c)
                paired+=1
    print(f"{paired} native counterfactual first/suffix schedules verify the capacity projection")
    for direction,shelf in SUPPORT:
        i,c,d=score(first,policy,(direction,shelf),True)
        assert i==((3,2) if direction=="LEFT" else (1,2))
        assert c==(2,2) and d==(4,1)
        assert score(first,policy,(direction,shelf),False)==(None,(2,2),(4,1))
        if not shelf:
            assert score(first,policy,(direction,shelf),False,True)==((2,2),None,(4,1))
    print("Four qualified native pose continuations serve both entries and the independent move")
    print("Four withheld-pose continuations keep the crossing and independent move; inspection remains owed")
    print("Blind use of the separately legal middle cell can block the already owed crossing")
    adverse(policy)

if __name__=="__main__":
    main()
