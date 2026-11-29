"""Controlled-recovery receiver and independent whole-information reference."""
from collections import defaultdict
from itertools import product
from brake import step
from core import Row,Event,admitted
CUT=2
A=(-1,0,1)
H=range(-1,2)
FIX=(1,-1)
CAP=4

def prefix(e):
    s=(1,1,0)
    trail=[s]
    for i,a in enumerate(FIX):
        s=step(s,a,e==i,True)
        trail.append(s)
    return trail

def scope_actions(x):
    return tuple(a for a in A if not a or (a==1 and x&2) or (a==-1 and x&1))

def checked(visible,scope):
    rows=[]
    for h in H:
        # The support is the fixed declared plant/failure model, not hidden
        # evaluator truth. Report filtering uses only the received speed bit.
        trail=prefix(h); start=trail[-1]
        if visible is not None and start[0]!=visible:continue
        options={}
        for a in scope_actions(scope):
            s=step(start,a,False,True)
            guard=max(abs(x[2]) for x in (*trail,s))<=CAP
            if s[:2]==(0,0) and guard:
                options[str(a)]=(Event(CUT,0,paid=('formation-stop',)),)
        r=(() if visible is None else ((CUT,'new',visible),))
        rows.append(Row(r,frozenset(),(Event(0,0,paid=('side',)),),options))
    views=admitted(rows,'new',CUT,{'formation-stop':CUT,'side':0},tuple(map(str,A)))
    return tuple(map(int,next(iter(views.values()))))

def direct(visible,scope):
    # Independent closed physical equations for this exact unit-speed family.
    # Each tuple below is (first speed, second speed, current gap, prior peak).
    subjects=((0,0,2,2),(1,0,-1,1),(0,1,3,3))
    good=[]
    for a in scope_actions(scope):
        passed=True
        for p,f,g,peak in subjects:
            if visible is not None and p!=visible:continue
            u=int(a==1 and p>0); v=int(a==-1 and f>0)
            passed &= (p-u==0 and f-v==0 and max(peak,abs(g+2*(f-p)+u-v))<=CAP)
        if passed:good.append(a)
    return tuple(good)

if __name__=='__main__':
    for v,m in product((None,0,1),range(4)):
        assert checked(v,m)==direct(v,m),(v,m,checked(v,m),direct(v,m))
    assert checked(None,3)==() and checked(0,3)==(-1,) and checked(1,3)==(1,)
    print('12 policy cells agree; no one-slot action guarantees stop without qualified evidence')
