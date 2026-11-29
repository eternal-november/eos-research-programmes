from fractions import Fraction as F
from math import inf
from rational import sin, witness, residual2
from projection import fixture, script, verify

def covers(arcs,L):
    # Endpoints included in every local certificate. Strict wall violation
    # is internal to the predicate, not omitted from the coverage test.
    hi=F(0)
    for lo,u in sorted(arcs):
        if u<0: continue
        if lo>hi:return False
        hi=max(hi,u)
        if hi>=L:return True
    return L==0

def main():
    for n in (1,4,12):
        L=F(1,10); a,cs,rows=fixture(L,n);h=a/n;s=h*h
        witness(L,n)
        low=(F(0),a-h/8)
        arcs=[(c-5*h/8,c+5*h/8) for c in cs]
        assert covers([low,*arcs],L)
        assert all(not covers([low,*arcs[:i],*arcs[i+1:]],L) for i in range(n))
        if n==4:
            assert verify(script(L,rows,a))=="unsat"
            assert verify(script(L,rows,a,unsafe=False,fix=0))=="sat"
            for i,t in enumerate(cs):
                assert verify(script(L,rows[:i]+rows[i+1:],a,fix=t))=="sat"
            # Independently check that each local closed interval intersects
            # no bad feasible pose for only the asserted pair/triple.
            locals=[(low,rows[-2:])]+[(p,[rows[i],*rows[-2:]]) for i,p in enumerate(arcs)]
            from projection import q
            for (l,u),rs in locals:
                full=script(L,rs,a)
                ins=f"(assert (and (<= {q(l)} t) (<= t {q(u)})))\n"
                v=verify(full.replace("(check-sat-using",ins+"(check-sat-using"))
                assert v=="unsat",((l,u),v)
        print(n,"essential anchors, exact closed cover; zero-pose and omissions verified")
    print("n=4: direct nonlinear UNSAT, feasible zero pose, 4 SAT omission witnesses, 5 local certificates")
if __name__=="__main__": main()
