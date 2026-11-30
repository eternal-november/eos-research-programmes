"""Integer margins and earliest-right-endpoint certificate for voluntary fixed tariffs."""
from itertools import product,combinations_with_replacement

def windows(worlds):
    # (holder cost, claimant benefit, sunk claimant preparation)
    return [(c+1,v-k-1) for c,v,k in worlds]

def common(I):
    lower=max(a for a,_ in I);upper=min(b for _,b in I)
    return lower if lower<=upper else None

def minimum_labels(I):
    if any(a>b for a,b in I):return None
    pts=[]
    for a,b in sorted(I,key=lambda q:q[1]):
        if not pts or pts[-1]<a:pts.append(b)
    return pts

def independent(I,n):
    pts=sorted(set(a for a,b in I)|set(b for a,b in I))
    for k in range(n+1):
        for trial in combinations_with_replacement(pts,k):
            if all(any(a<=p<=b for p in trial) for a,b in I):return list(trial)
    return None

def hold_up(c,v,k):
    # Complete-information one-off posting after sunk preparation.
    eligible=[p for p in range(v+1) if v-p>=1 and p-c>=1]
    p=max(eligible,default=None)
    return p,False if p is None else v-p-k>=1

GROUPS=(((1,6,2),(2,7,2),(2,6,2)),((6,12,2),(7,13,2),(7,12,2)))
def main():
    a,b=(windows(g) for g in GROUPS)
    assert common(a)==3 and common(b)==8 and common(a+b) is None
    assert len(minimum_labels(a+b))==2
    assert all(hold_up(*g)[1] is False for group in GROUPS for g in group)
    opts=[(a,b) for a in range(4) for b in range(a,4)]
    checks=0
    for n in range(1,6):
        for t in combinations_with_replacement(opts,n):
            reference=independent(t,n);got=minimum_labels(t)
            assert len(reference)==len(got) and all(any(a<=p<=b for p in got) for a,b in t)
            checks+=1
    print(f"{checks} exact bounded minimum-price-label checks")
    print("both private regimes admit voluntary action jointly; one fixed tariff is impossible, two certified labels suffice")
    print("unrestricted complete-information repricing by the successor leaves insufficient ex-ante return")
if __name__=="__main__":main()
