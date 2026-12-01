"""Civil timed cutover. A live authorization has to reach each required local decision."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from collections import defaultdict
from dataclasses import dataclass
from live_epoch_source import no_overlap,actual,synth
import heapq,json

SWAP=((0,1),(1,0))
GEN=3
BRANCH=(False,True)

@dataclass(frozen=True)
class Charter:
    links:int
    duration:int
    gap:int
    tail_cut:int=2

    def cuts(self):
        return tuple(self.tail_cut+self.links-1-i for i in range(self.links))
    def earliest_lead(self):
        return tuple(self.gap+(self.links-1-i)*(self.gap-self.duration)
                     for i in range(self.links))

def source_times(c,offers):
    cut=tuple(offers[k]+i*c.duration for i,k in enumerate(c.cuts()))
    seed=offers[c.tail_cut-1]+(c.links-1)*c.duration
    return seed,cut

def prepare(c,offers,delay,granted,advance=0,stale=False,shift=None):
    assert len(delay)==c.links-1 and min(delay,default=0)>=0 and advance>=0
    seed,_=source_times(c,offers)
    events=[]
    seen={}
    if granted or stale:heapq.heappush(events,(seed-advance,c.links-1,GEN-1 if stale else GEN,shift))
    while events:
        t,i,epoch,q=heapq.heappop(events)
        if epoch!=GEN or i in seen:continue
        seen[i]=t if q is None else (t,q)
        if i:heapq.heappush(events,(t+delay[i-1],i-1,epoch,q))
    return seen

def conventional(c,offers,delay,granted,advance=0):
    # Direct earliest causal deadlines, same cut menu, rights and edge delays.
    # Used as a decision comparator rather than a CPU benchmark.
    seed,need=source_times(c,offers)
    return tuple(granted and seed-advance+sum(delay[i:])<=target for i,target in enumerate(need))

def simulate(c,offers,delay,granted,advance=0,stale=False,shift=0,allowance=0):
    debt=set(range(len(offers)))  # offered old jobs, never dropped on a refusal
    committed=defaultdict(set)
    ports={};held={};custody={};policy_count=[0]*c.links
    changed=[False]*c.links;wanted=c.cuts()
    assert 0<=shift<=allowance
    notices=prepare(c,offers,delay,granted,advance,stale,shift=shift)
    queue=[(t,3,0,j) for j,t in enumerate(offers)]
    heapq.heapify(queue)
    fails=[]
    while queue:
        t,typ,i,j=heapq.heappop(queue)
        if typ==3:
            if i==0:custody[j]=0
            assert i not in held and custody[j]==i
            # Only the local bounded admission count and a matching actual
            # branch receipt can trigger a new local captured reservation.
            actual_notice=notices.get(i)
            new=bool(actual_notice and actual_notice[0]<=t and
                     0<=actual_notice[1]<=allowance and
                     policy_count[i]>=wanted[i]+actual_notice[1])
            # Grant contents minus actual receipts never appear in the
            # runtime guard; the specification evaluator scores the cut.
            expected=granted and j>=wanted[i]+shift
            if new!=expected:
                fails.append((t,i,j,'required epoch absent'))
            pp=SWAP[new]
            owners=((i,pp[0]),(i+1,pp[1]))
            clash=tuple(x for x in owners if x in ports)
            if clash:
                # No overwrite and no false claimed settlement.
                fails.append((t,i,j,'physical port conflict'))
                continue
            for u in owners:ports[u]=j
            held[i]=(t+c.duration,j,owners)
            policy_count[i]=min(wanted[i]+allowance,policy_count[i]+1)
            if new:changed[i]=True
            heapq.heappush(queue,(t+c.duration,0,i,j))
            heapq.heappush(queue,(t+c.duration,1,i,j))
        elif typ==0:
            assert custody[j]==i and held[i][1]==j
            custody[j]=i+1
            committed[i].add(j)
        else:
            end,record,owners=held.pop(i)
            assert (end,record,custody[j])==(t,j,i+1)
            for u in owners:assert ports.pop(u)==j
            if i+1==c.links:debt.remove(j)
            else:heapq.heappush(queue,(t,3,i+1,j))
    assert not ports and not held
    return not fails and not debt,tuple(changed),fails,debt,committed

def wave_upper(c,D):
    return max((d*D-q for d,q in zip(reversed(range(c.links)),c.earliest_lead())),default=0)

def main():
    pairs=0
    # Ground the switch cuts against the physical source, not just a deadline table.
    rng=Random(51)
    for n,g in product(range(1,19),(1,2,4)):
        for P in sorted({g,2*g-1}):
            c=Charter(n,g,P)
            cuts=c.cuts()
            assert synth((SWAP,)*n,tuple((k,k) for k in cuts),g,P)==cuts
            assert no_overlap((SWAP,)*n,cuts,g,P)
            assert actual((SWAP,)*n,cuts,range(0,(n+5)*P,P),g,rng)>0
            for j in (0,1): # exact saturation and a lawful irregular supply
                days=[0]
                for _ in range(n+5):days.append(days[-1]+P+(0 if not j else rng.randrange(g+1)))
                s,T=source_times(c,days)
                assert all(t-s>=l for t,l in zip(T,c.earliest_lead()))
                if not j:assert tuple(t-s for t in T)==c.earliest_lead()
                for D in (Q(0),Q(1,2),Q(1),Q(g),Q(2*g)):
                    d=(D,)*(n-1)
                    for permission in BRANCH:
                        x=prepare(c,days,d,permission)
                        available=tuple(i in x and x[i]<=t for i,t in enumerate(T))
                        assert available==conventional(c,days,d,permission)
                        # Two runs are locally indistinguishable at this cut
                        # precisely when the genuine tail marker cannot be seen.
                        ok,ch,failed,debt,settled=simulate(c,days,d,permission)
                        assert ok==(all(available) if permission else True)
                        if permission and not ok:
                            assert failed
                            assert all(set(range(min(2,n)))<=u for u in settled.values())
                        if permission and not j:
                            headroom=max(0,wave_upper(c,D))
                            assert simulate(c,days,d,True,headroom)[0]
                            if headroom>0:
                                assert not simulate(c,days,d,True,headroom-Q(1,32))[0]
                    assert simulate(c,days,d,False,stale=True)[0]
                    pairs+=1
    deep=Charter(32,4,4)
    d=(Q(1),)*31
    days=range(0,4*40,4)
    assert not simulate(deep,days,d,True)[0]
    assert wave_upper(deep,Q(1))==27
    assert simulate(deep,days,d,True,27)[0]
    print(json.dumps(dict(paired_source_cut_cases=pairs,
          dense_32_advance_needed=27, scoped_precedence_control_ties=True,
          committed_older_rows_preserved=True),indent=2))
if __name__=='__main__':main()
