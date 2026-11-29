"""Exact on one preemptible unit quantum source with integer release windows."""
from functools import lru_cache
from itertools import product
from pathlib import Path
from collections import Counter
from fractions import Fraction
import sys


def known_capacity(mask, i, j):
    return (mask & ((1<<j)-(1<<i))).bit_count()


def due_only(work, mask, h):
    return all(sum(p for _,_,d,p in work if d<=k)<=known_capacity(mask,0,k)
               for k in range(h+1))


def feasible(work, low, h):
    return all(sum(p for _,r,d,p in work if i<=r and d<=j)<=low(i,j)
               for i in range(h) for j in range(i+1,h+1))


def residual(work, low, h):
    """For each query window take min slack over all containing windows."""
    R={(i,j):low(i,j)-sum(p for _,r,d,p in work if i<=r and d<=j)
       for i in range(h) for j in range(i+1,h+1)}
    return {x:min(v for (i,j),v in R.items() if i<=x[0] and x[1]<=j)
            for x in R}


@lru_cache(None)
def brute(work, mask):
    """Different oracle: assign one quantum to any enabled unused legal slot."""
    if not work:
        return True
    r,d,p=work[0]
    possible=mask & ((1<<d)-(1<<r))
    while possible:
        s=possible & -possible
        tail=work[1:] if p==1 else ((r,d,p-1),)+work[1:]
        if brute(tail,mask^s):
            return True
        possible^=s
    return False


def check_brute(work,mask):
    return brute(tuple(sorted((r,d,p) for _,r,d,p in work)),mask)


def execute(work, mask, h, admit=None):
    # Future events live with the source, not the dispatcher. The policy
    # sees (name,due,remaining) only when an actual slot release occurs.
    source=work if admit is None else work+(admit,)
    assert len({x for x,*_ in source})==len(source)
    remaining={}
    events=[]
    for t in range(h):
        for x,r,d,p in source:
            if r==t:
                remaining[x]=[d,p]
        if mask>>t&1:
            possible=[(d,name) for name,(d,p) in remaining.items() if p and t<d]
            if possible:
                _,name=min(possible)
                remaining[name][1]-=1
                events.append((t,name))
    return events,{x for x,(_,p) in remaining.items() if p}


def audit():
    h=4
    windows=[(r,d,p) for d in range(1,h+1) for r in range(d) for p in (1,2)]
    family=(0b0111,0b1110,0b1011)
    counts=Counter()
    assert min(known_capacity(m,1,3) for m in (0b0110,0b1001))==0
    assert min(known_capacity(m,0,3) for m in (0b0110,0b1001))-min(known_capacity(m,0,1) for m in (0b0110,0b1001))==1
    for w,z in product(windows,repeat=2):
        old=(('a',*w),('b',*z))
        for m in range(1<<h):
            ans=check_brute(old,m)
            assert ans==feasible(old,lambda i,j:known_capacity(m,i,j),h)
            assert ans==(not execute(old,m,h)[1])
            counts['individual calendars']+=1
            if not ans and due_only(old,m,h):
                counts['due-only false positives']+=1
        low=lambda i,j:min(known_capacity(m,i,j) for m in family)
        R=residual(old,low,h)
        ok=feasible(old,low,h)
        for a,r,d,p in (('c',*f) for f in windows):
            work=old+((a,r,d,p),)
            ans=all(check_brute(work,m) for m in family)
            assert ans==all(not execute(work,m,h)[1] for m in family)
            assert ans==feasible(work,low,h)==(ok and R[r,d]>=p)
            counts['uncertain admission/EDF/tree comparisons']+=1
    print(sorted(counts.items()))
    # Correlation witness: the multiset of complete supply histories and
    # the multiset of release histories are both held fixed.
    h=5
    supply=(0b01111,0b10111)
    old=(('old',1,2,1),('old',0,2,1))
    extra=('extra',1,4,2)
    for coupling,want in (((0,1),True),((1,0),False)):
        histories=tuple((m,(old[i],)) for m,i in zip(supply,coupling))
        def load(work,i,j):
            return sum(p for _,r,d,p in work if i<=r and d<=j)
        def slack(i,j):
            return min(known_capacity(m,i,j)-load(work,i,j)
                       for m,work in histories)
        R=residual((),slack,h)
        separate=lambda i,j:min(known_capacity(m,i,j) for m in supply)-max(load((x,),i,j) for x in old)
        ans=R[1,4]>=2
        assert ans==want==all(check_brute(work+(extra,),m)
                              for m,work in histories)
        assert ans==all(not execute(work+(extra,),m,h)[1]
                        for m,work in histories)
        assert feasible((),slack,h)
        assert residual((),separate,h)[1,4]==1
        print('joint',coupling,ans,'same-marginals lower',1)



def actual_candidate(r, policy):
    work=(('pre-existing check',0,5,3),('late-authority task',r,19,3),
          ('withdrawal',0,20,13),('unrelated follow-through',0,24,2))
    amend=('new request',16,19,1)
    mask=(1<<24)-1
    low=lambda i,j:known_capacity(mask,i,j)
    truth=check_brute(work+(amend,),mask)
    # Candidate decision at same cut; release times are protected known
    # minima for the model, not scheduler predictions from an old report.
    if policy=='window':
        accept=residual(work,low,24)[16,19]>=1
        assert accept==truth
    else:
        accept=due_only(work+(amend,),mask,24)
        assert accept
    events,pending=execute(work,mask,24,amend if accept else None)
    assert 'unrelated follow-through' not in pending and 'withdrawal' not in pending
    # Optional was admitted as due-19. If it cannot run, the late job loses
    # a quantum (ordinary EDF cannot satisfy both regardless of tie order).
    assert not pending or not truth and accept and pending<= {'new request','late-authority task'}
    def motion(c):
        return sum(t<c and x=='withdrawal' for t,x in events)
    separation=[Fraction(3)+Fraction(motion(c)-c,8) for c in range(21)]
    assert min(separation)==Fraction(17,8)
    return accept,truth,tuple(sorted(pending)),str(min(separation))


if __name__=='__main__':
    t=Path(sys.argv[1]).read_text().splitlines()
    assert t.count('87 1 1 grant guard 1 1 1 1 1 2 1')==1
    assert t.count('87 1 1 grant direct 1 1 1 1 1 2 1')==1
    audit()
    for r,rule in product((15,16),('due','window')):
        print(r,rule,*actual_candidate(r,rule))
