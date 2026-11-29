"""Finite joint chance scores under one fixed prior and persistent type."""
from fractions import Fraction as F
from itertools import product
from math import comb,ceil,log2

PRIORS=(F(1,3),F(2,3))
CALIBRATION={
    0:(F(1,3),F(1,4)),
    1:(F(2,3),F(3,4)),
}
MUNION=(F(1,8),F(1,2))
BASE=F(1,8)

def score(n,k):
    a,b=n; i,j=k
    odds=F(2)*F(2)**(2*i-a)*F(3)**(2*j-b)
    return BASE+(MUNION[1]-BASE)*odds/(odds+1)

def likelihood(n,k,theta):
    return eval_counts(n,k,CALIBRATION[theta])

def eval_counts(n,k,ps):
    p=F(1)
    for total,hit,beta in zip(n,k,ps):
        p*=beta**hit*(1-beta)**(total-hit)
    return p

def whole(n,q,prior):
    # Compute with the same prior and type across every branch. The immutable
    # old event U=0 is counted whether or not the new job is accepted.
    extra=F(0)
    for k in product(*(range(i+1) for i in n)):
        if score(n,k)<=q:
            a=likelihood(n,k,1)
            for m,g in zip(n,k):a*=comb(m,g)
            extra+=a
    return BASE+(MUNION[1]-BASE)*prior*extra

def direct(seq,q,prior):
    cats=CALIBRATION
    heads=["".join(s) for s in product("01",repeat=len(seq))]
    totals=F(0)
    for head in heads:
        L=[]
        for x in (0,1):
            p=F(1)
            for t,y in zip(seq,head):
                b=cats[x][t]
                p*=b if y=="1" else (1-b)
            L.append(p)
        k=tuple(sum(y=="1" for t,y in zip(seq,head) if t==j) for j in (0,1))
        vals=[]
        for p in PRIORS:
            mass0,mass1=(1-p)*L[0],p*L[1]
            denom=mass0+mass1
            vals.append((mass0*MUNION[0]+mass1*MUNION[1])/denom)
        assert max(vals)==score(tuple(seq.count(j) for j in (0,1)),k)
        take=max(vals)<=q
        for theta in (0,1):
            for u in range(8):
                fail=(u==0) or (take and theta==1 and u<4)
                if fail:totals+=L[theta]*(prior if theta else (1-prior))/8
    return totals

def audit():
    for n in ((1,1),(2,2),(4,4),(8,8),(16,16),(64,64)):
        keys=list(product(*(range(i+1) for i in n)))
        scores=sorted({score(n,k) for k in keys})
        assert len(scores)==len(keys)
        assert len({sum(s<=q for q in scores) for s in scores})==len(keys)
        print(n,len(scores),(len(scores)-1).bit_length(),len(scores)-1,"sufficient ordered cut tests")
    for n in ((1,1),(2,2),(3,2)):
        seq=tuple(range(2))*(min(n))
        if n[0]!=n[1]:seq+=(0,)*(n[0]-n[1])
        for q in (F(1,4),F(1,3),F(2,5)):
            x=[whole(n,q,p) for p in PRIORS]
            assert x==[direct(seq,q,p) for p in PRIORS]
            print(n,q,*(str(z) for z in x))
if __name__=="__main__":audit()

def calibrated_cells(n):
    for k in product(*(range(i+1) for i in n)):
        multiplicity=1
        for a,b in zip(n,k):multiplicity*=comb(a,b)
        yield k,tuple(multiplicity*likelihood(n,k,x) for x in (0,1))

def solve_admissions(n,conditional_cap,whole_cap):
    cells=[(k,w) for k,w in calibrated_cells(n) if score(n,k)<=conditional_cap]
    def metrics(subset,p):
        f=BASE
        good=F(0)
        for k,(a,b) in subset:
            f+=(MUNION[1]-BASE)*p*b
            good+=F(7,8)*(1-p)*a+F(1,2)*p*b
        return f,good
    choices=[]
    for bits in product((0,1),repeat=len(cells)):
        sub=[x for x,on in zip(cells,bits) if on]
        vals=[metrics(sub,p) for p in PRIORS]
        if max(x for x,_ in vals)<=whole_cap:
            choices.append((min(y for _,y in vals),tuple(k for k,_ in sub),vals))
    # Tie-break on a conventional deterministic chosen-cell ordering.
    objective,admitted,vals=max(choices)
    return set(admitted),vals

def optimal_randomized(n,q,cap):
    """Exact fractional knapsack for this scope, with an independent coin."""
    cells=[(k,w) for k,w in calibrated_cells(n) if score(n,k)<=q]
    # In the stated conditional-cap regime every admitted cell's higher
    # mode mass depresses service; both objectives bind at p=max(PRIORS).
    assert all(F(7,8)*x>=F(1,2)*y for _,(x,y) in cells)
    p=max(PRIORS)
    rows=[]
    for k,(x,y) in cells:
        added=(MUNION[1]-BASE)*p*y
        useful=F(7,8)*(1-p)*x+F(1,2)*p*y
        rows.append((useful/added,k,added,useful))
    allocated=[];left=cap-BASE;u=F(0)
    for r,k,added,useful in sorted(rows,reverse=True):
        f=max(0,min(1,left/added))
        if f:allocated.append((k,f))
        left-=f*added
        u+=f*useful
    return cap-left,u,allocated

def original_order_optimum(n,q,cap):
    """Direct finite comparison: deterministic raw history policies."""
    seq=tuple([0]*n[0]+[1]*n[1])
    candidates=[]
    for z in product((0,1),repeat=len(seq)):
        k=tuple(sum(v for i,v in zip(seq,z) if i==j) for j in (0,1))
        if score(n,k)<=q:candidates.append((z,likelihood(n,k,0),likelihood(n,k,1)))
    best=(F(0),())
    p=max(PRIORS)
    assert all(F(7,8)*a>=F(1,2)*b for _,a,b in candidates)
    for flags in product((0,1),repeat=len(candidates)):
        chosen=[(z,a,b) for (z,a,b),on in zip(candidates,flags) if on]
        risk=BASE+(MUNION[1]-BASE)*p*sum(b for _,a,b in chosen)
        gain=sum((F(7,8)*(1-p)*a+F(1,2)*p*b for _,a,b in chosen),F(0))
        if risk<=cap:best=max(best,(gain,tuple(z for z,_,_ in chosen)))
    return best
