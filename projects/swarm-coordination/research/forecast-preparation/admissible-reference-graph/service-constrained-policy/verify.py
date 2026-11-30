from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import subprocess
import sys

CAPS=(4,5)
MODES=range(7)
POLICIES=(("none",0),("fixed",0),("fixed",1),("causal",0),("guard",0),("hold",0))
EXE=Path(sys.argv[1]).resolve()

def model(g,x,cap,mode,kind,d,stage):
    g_current=g ^ int(mode in (4,5))
    m=g if mode not in (1,2) else -1
    if kind=="fixed": chosen=d
    elif kind=="causal" and m>=0: chosen=1-m
    elif kind=="guard" and m==g_current: chosen=1-m
    elif kind=="hold" and mode!=6 and m==g_current: chosen=1-m
    else: chosen=-1
    g_effect=g_current ^ int(mode==6)
    attempted=int(chosen>=0)
    budget_ok=int(chosen!=g_effect or cap==5)
    ledger=[0,0]
    if attempted: ledger[chosen]+=1
    if budget_ok: ledger[g_effect]+=4
    qualified=attempted*int(mode not in (3,5))
    probe=qualified*x
    deployed=int(stage==x)
    return (m,chosen,probe,budget_ok,1,deployed,*ledger,attempted,qualified)

def native(g,x,c,m,k,d,s):
    return tuple(map(int,subprocess.check_output(
        [str(EXE),str(g),str(x),str(c),str(m),str(d),k,str(s)],text=True).split()))

def observed(row):
    marker,chosen,probe,old,side,target,p,q,debit,qualified=row
    return (marker,chosen,probe if qualified else None,old,side,p,q,debit,qualified)

def lift(a,b,u):
    return F(a,a+b+u),F(a+u,a+b+u)

def maximin(l,h):
    return max(l,1-h,F(1,2))

def main():
    rows={}
    for g,x,c,m,(k,d),s in product(range(2),range(2),CAPS,MODES,POLICIES,[-1,0,1]):
        args=g,x,c,m,k,d,s
        direct=model(*args)
        seen=native(*args)
        assert seen==direct,(args,seen,direct)
        rows[args]=seen
    print(f"{len(rows)} matched native/source and direct traces")
    gcounts=((3,1),(3,1))
    laws=(gcounts,tuple(row[::-1] for row in gcounts))
    # Both laws present the same public role frequencies; p(X=1) differs.
    def dist(law,cap,mode,kind,chosen):
        out=Counter()
        for g,x in product(range(2),repeat=2):
            out[observed(rows[g,x,cap,mode,kind,chosen,-1])]+=law[g][x]
        return +out
    for g,x in product(range(2),repeat=2):
        assert rows[g,x,4,0,"causal",0,-1][3]==1
        assert rows[g,x,4,4,"causal",0,-1][3]==0
        assert rows[g,x,4,4,"guard",0,-1][3]==1
        assert rows[g,x,4,4,"guard",0,-1][-1]==0
        assert rows[g,x,4,6,"guard",0,-1][3]==0
        assert rows[g,x,4,6,"hold",0,-1][3]==1
        assert rows[g,x,4,6,"hold",0,-1][-1]==0
        assert rows[g,x,4,3,"causal",0,-1][-2:]==(1,0)
        assert rows[g,x,4,3,"causal",0,-1][2]==0 # charged, not a negative label
        for xstage in range(2):
            assert rows[g,x,4,0,"none",0,xstage][5]==int(xstage==x)
    assert dist(laws[0],4,0,"none",0)==dist(laws[1],4,0,"none",0)
    for d in range(2):
        for law in laws:
            dd=dist(law,4,0,"fixed",d)
            assert sum(n for o,n in dd.items() if not o[3])==4
        assert dist(laws[0],5,0,"fixed",d)!=dist(laws[1],5,0,"fixed",d)
        assert all(o[3] for o in dist(laws[0],5,0,"fixed",d))
    assert dist(laws[0],4,0,"causal",0)!=dist(laws[1],4,0,"causal",0)
    assert dist(laws[0],4,1,"causal",0)==dist(laws[1],4,1,"causal",0)
    assert dist(laws[0],4,3,"causal",0)==dist(laws[1],4,3,"causal",0)
    for law,good in zip(laws,[0,1]):
        r=[sum(law[g][x]*rows[g,x,4,0,"none",0,stage][5]
               for g,x in product(range(2),repeat=2)) for stage in range(2)]
        assert r[good]==6 and r[1-good]==2
    print("cap 4: both laws have identical admissible fixed transcripts; causal calibration separates")
    print("cap 5: fixed experiment separates at unchanged task; point check rejects an already stale cue; only the declared hold check protects a later rebind at cap 4")
    print("screened probe erasure is unknown despite physical charge; optimal frozen preparation yields 6/8 vs 2/8 in each law")
    intervals=risks=fixed=0
    for n in range(1,24):
      for a in range(n+1):
        for b in range(n-a+1):
          u=n-a-b
          l,h=lift(a,b,u)
          ps=[F(a+c,n) for c in range(u+1)]
          assert (min(ps),max(ps))==(l,h)
          intervals+=1
          z=max(min(t*p+(1-t)*(1-p) for p in ps) for t in (F(0),F(1,2),F(1)))
          assert z==maximin(l,h)
          risks+=1
    for den in range(1,40):
      for n0 in range(den+1):
        for n1 in range(den-n0+1):
          r0,r1=F(n0,den),F(n1,den)
          old_loss=(r0+r1)/2
          assert (old_loss==0)==(r0==r1==0)
          for tol in (F(0),F(1,16),F(1,4),F(1,2)):
            assert (old_loss<=tol)==(r0+r1<=2*tol)
          fixed+=1
    print(f"{intervals} sharp missing-label intervals; {risks} exact maximin decisions; {fixed} fixed-mixture service-loss checks")

if __name__=="__main__":
    main()
