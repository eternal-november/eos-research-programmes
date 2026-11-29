"""One preemptible unit-service actuator; deadlines/costs in simulation ticks."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

def loads(work, k):
    return sum(p for d,p in work if d<=k)

def cuts(work):
    return sorted({d for d,p in work})

def admissible(work, supply=lambda k:k):
    return all(loads(work,k)<=supply(k) for k in cuts(work))

def floor(work, c, supply=lambda k:k):
    """Largest additional work that can complete by c, or -1 if existing work impossible."""
    if not admissible(work,supply):
        return -1
    return min(supply(k)-loads(work,k) for k in set(cuts(work))|{c} if k>=c)

@lru_cache(None)
def exact(work, losses):
    """Independent oracle: one service quantum from any released unfinished job."""
    work=tuple((d,p) for d,p in work if p)
    if not work:
        return True
    if any(d<=0 for d,p in work):
        return False
    if losses & 1:
        return exact(tuple((d-1,p) for d,p in work),losses>>1)
    # A gratuitous idle step cannot help with all jobs already available.
    return any(exact(tuple(sorted((d-1,p-(i==j)) for j,(d,p) in enumerate(work))),losses>>1)
               for i in range(len(work)))

def oracle(work,losses=0):
    return exact(tuple(sorted(work)),losses)

def supplied(losses,k):
    return k - (losses & ((1<<k)-1)).bit_count()

def audit():
    c=Counter()
    jobs=tuple(product(range(1,6),range(1,4)))
    for work in product(jobs, repeat=2):
        for t,r in product(range(1,6),range(1,6)):
            demand=work+((t,r),)
            truth=oracle(demand)
            assert truth==admissible(demand)==(floor(work,t)>=r)
            c['oracle positive']+=truth
            c['oracle comparisons']+=1
    calendars=(0b00001,0b10000,0b01010)
    for work in product(jobs,repeat=2):
        for t,r in product(range(1,6),range(1,6)):
            family=tuple(oracle(work+((t,r),),losses) for losses in calendars)
            lower=lambda k:min(supplied(losses,k) for losses in calendars)
            assert all(family)==admissible(work+((t,r),),lower)==(floor(work,t,lower)>=r)
            assert all(admissible(work+((t,r),),lambda k:supplied(losses,k))==ok
                       for losses,ok in zip(calendars,family))
            c['uncertain supply comparisons']+=1
            c['uncertain supply positive']+=all(family)
    assert supplied(1<<18,24)==supplied(1<<22,24)==23
    same=((5,4),(19,3),(24,2))
    assert floor(same,20,lambda k:supplied(1<<18,k))==12
    assert floor(same,20,lambda k:supplied(1<<22,k))==13
    assert floor(((5,4),),3)==1 # later deadline tighter than the motion cut
    # The suffix minimum is fully abstract for all nonnegative cumulative
    # amendments at a fixed cut; verify it updates after any admitted batch.
    for r in product(range(4),repeat=4):
        f=lambda row:tuple(min(row[i:]) for i in range(len(row)))
        for cost in product(range(4),repeat=4):
            if tuple(sorted(cost)) != cost:
                continue
            ok=all(a<=b for a,b in zip(cost,r))
            assert ok==all(a<=b for a,b in zip(cost,f(r)))
            if ok:
                assert f(tuple(b-a for a,b in zip(cost,r))) == f(tuple(b-a for a,b in zip(cost,f(r))))
            c['profile checks']+=1
    # Two native-calendar-shaped histories share the old amendment export.
    # Legally moving an older deadline from 2 to 3 reveals their distinction.
    cap_a=(1,1,2);cap_b=(0,1,2)
    for due,want in ((2,(0,0)),(3,(1,0))):
        assert tuple(floor(((due,1),),1,lambda k:cap[k-1])
                     for cap in (cap_a,cap_b))==want
    print(sorted(c.items()))

def trace_case(amend_at, due, guard):
    # Slots serve actual movement or actual work, never both. Also preserve
    # a useful 2-slot obligation at 24, outside the courier's motion window.
    # id -> [absolute due, remaining permitted work]
    work={'older-check':[5,4], 'earlier-work':[19,3],
          'unrelated-post-cut':[24,2], 'withdrawal':[20,13]}
    events=[]
    accepted=None
    for t in range(24):
        if t==amend_at:
            old=tuple((d-t,p) for d,p in work.values() if p)
            new=(due-t,1)
            admitted=admissible(old+(new,))
            assert admitted==oracle(old+(new,))
            accepted=admitted if guard else True
            if accepted:
                work['amendment']=[due,1]
        options=[(d,j) for j,(d,p) in work.items() if p and d>t]
        if not options:
            continue
        d,j=min(options)
        work[j][1]-=1
        events.append((t,j))
        assert sum(1 for u,_ in events if u==t)==1
    def count(j,t=24):
        return sum(s<t and i==j for s,i in events)
    # Unit squares from the pinned suffix, with exact eighth-tick arithmetic.
    # Horizontal divergence cannot increase: courier advances each slot;
    # along the line the obstacle advances by same amount or stands still.
    # Interpolating linearly between sampled cuts gives the same verdict.
    sep=[F(5,2)+F(1,2)+F(count('withdrawal',t)-t,8) for t in range(21)]
    sweep=min(sep)>2
    assert sweep==(count('withdrawal',20)>=13)
    assert count('older-check',5)==4 and count('earlier-work',19)==3
    assert count('unrelated-post-cut',24)==2
    assert not accepted or count('amendment',due)==1
    return accepted,sweep,count('withdrawal',20),str(sep[-1])

if __name__=='__main__':
    import sys
    from pathlib import Path
    prior=Path(sys.argv[1]).read_text().splitlines()
    assert prior.count('87 1 1 grant guard 1 1 1 1 1 2 1')==1
    assert prior.count('87 1 1 grant direct 1 1 1 1 1 2 1')==1
    audit()
    for at,due,guard in product((0,4),(19,21),(False,True)):
        row=trace_case(at,due,guard)
        assert row[:3]==((not guard) or due==21,guard or due==21,13 if guard or due==21 else 12)
        print(at,due,guard,*row)
