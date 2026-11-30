"""Actual cut-by-cut collision and service scoring for a late owed entrant."""
from itertools import product
from native_case import N, begin, move, SUPPORT

# Actions only after a checked current-epoch closure or observed arrival.
def plan(result, deadline):
    if result == "fenced": return "inspect-first"
    if result == "entered" and deadline >= 5: return "entrant-first"
    return "preserve-unrelated"

def trace(bearing,shelf,decision,deadline,actual):
    w,obs=begin("forward",bearing,shelf)
    inspector,entrant,target=(3,7,(3,2)) if obs=="parked-1" else (1,6,(1,2))
    F,L,R,I=N.Action.FORWARD,N.Action.LEFT,N.Action.RIGHT,N.Action.NOOP
    paid={}
    idle=lambda:move(w,2,I)
    def forward(i, duty=None):
        before=w._cur_steps
        p=move(w,i,F)
        assert w._cur_steps==before+1
        if duty and p==target:
            assert duty not in paid
            paid[duty]=w._cur_steps
        return p
    if actual=="entered":
        assert forward(entrant,"entrant")==target
    else:
        idle()
    assert w._cur_steps==2
    if decision=="inspect-first":
        reached=forward(inspector,"inspection")
        if reached==target:
            move(w,inspector,R if target[0]==1 else L)
            assert forward(inspector)==(0 if target[0]==1 else 4,2)
            assert forward(entrant,"entrant")==target
            idle()
        else:
            assert actual=="entered"
            # Tight case continuation only; independent crossing still proceeds.
            for _ in range(4):idle()
    elif decision=="entrant-first":
        assert actual=="entered"
        move(w,entrant,L if target[0]==1 else R)
        assert forward(entrant)==(0 if target[0]==1 else 4,2)
        assert forward(inspector,"inspection")==target
        idle();idle()
    else:
        for _ in range(5):idle()
    assert w._cur_steps==7
    assert forward(4)==(2,2)
    assert forward(5)==(4,1)
    paid["crossing"]=8;paid["unrelated"]=9
    assert len({(a.x,a.y) for a in w.agents})==w.n_agents
    bounds={"inspection":deadline,"entrant":6,"crossing":8,"unrelated":9}
    return paid,all(paid.get(d,99)<=n for d,n in bounds.items())

def main():
    options=("inspect-first","entrant-first","preserve-unrelated")
    for base,deadline,actual in product(SUPPORT,(3,5),("entered","fenced")):
        viable=[]
        for option in options:
            if option=="entrant-first" and actual=="fenced":
                continue
            p,ok=trace(*base,option,deadline,actual)
            if ok:viable.append(option)
        result=plan(actual,deadline)
        p,ok=trace(*base,result,deadline,actual)
        assert ok==bool(viable) and (not ok or result in viable)
        assert p["crossing"]==8 and p["unrelated"]==9
    print("16 native trace/deadline cases: the conditional controller matches the finite schedule control")
    print("Tight cut 3: a fenced entrant stays owed and can later run; an entered one blocks inspection")
    print("Wider cut 5: native clearance enables either closure outcome without repeating the earlier effect")

if __name__=="__main__":
    main()
