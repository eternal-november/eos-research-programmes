"""Earliest grounded persistent fact per cut; rules can run concurrently."""
from dataclasses import dataclass
from random import Random
from heapq import heappush, heappop
from re import fullmatch
import sys

@dataclass(frozen=True)
class Rule:
    output: int
    needs: tuple
    opens: int
    lag: int

def solve(count,roots,rules):
    avail=[None]*count
    for p,t in roots.items():avail[p]=t
    for _ in range(count+1):
        new=avail.copy()
        for r in rules:
            times=[avail[p] for p in r.needs]
            if None in times:continue
            t=max([r.opens]+times)+r.lag
            prv=new[r.output]
            if prv is None or t<prv:new[r.output]=t
        if new==avail:return tuple(avail)
        avail=new
    raise AssertionError("an earliest proof branch cannot require a repeated fact")

def efficient(count,roots,rules):
    # Label-setting for guarded AND-OR rules; only finalized premises can fire.
    available=[None]*count
    dependencies=[[] for _ in range(count)]
    remaining=[len(r.needs) for r in rules]
    high=[r.opens for r in rules]
    Q=[]
    proof={}
    for p,t in roots.items():heappush(Q,(t,p,-1))
    for j,r in enumerate(rules):
        if not r.needs:heappush(Q,(r.opens+r.lag,r.output,j))
        for p in r.needs:dependencies[p].append(j)
    while Q:
        t,p,i=heappop(Q)
        if available[p] is not None:continue
        available[p]=t
        proof[p]=(t,i)
        for j in dependencies[p]:
            remaining[j]-=1
            high[j]=max(high[j],t)
            if remaining[j]==0:
                r=rules[j];heappush(Q,(high[j]+r.lag,r.output,j))
    # A proof can be audited in finalization order even for equal timestamps.
    seen={}
    for p,(t,i) in proof.items():
        if i<0:assert roots[p]==t
        else:
            r=rules[i]
            assert r.output==p
            assert t==max([r.opens]+[seen[q] for q in r.needs])+r.lag
        seen[p]=t
    return tuple(available)

def steps(count,roots,rules,horizon):
    # Time-expanded Boolean forward chaining; no earliest-time Bellman recurrence.
    trace=[]
    first=[None]*count
    active=set()
    for t in range(horizon+1):
        active.update(p for p,s in roots.items() if s==t)
        while True:
            more=set(active)
            for r in rules:
                cut=t-r.lag
                if cut>=r.opens and set(r.needs).issubset(active if cut==t else trace[cut]):
                    more.add(r.output)
            if active==more:break
            active=more
        for p in active:
            if first[p] is None:first[p]=t
        trace.append(frozenset(active))
    return tuple(first)

def run():
    rng=Random(6047)
    for _ in range(1500):
        n=rng.randint(1,8);h=15
        roots={p:rng.randrange(5) for p in range(n) if rng.randrange(4)==0}
        rules=[Rule(rng.randrange(n),tuple(rng.sample(range(n),rng.randrange(min(n,3)+1))),
                    rng.randrange(6),rng.randrange(4)) for _ in range(rng.randrange(25))]
        ans=solve(n,roots,rules)
        assert efficient(n,roots,rules)==ans
        assert tuple(t if t is not None and t<=h else None for t in ans)==steps(n,roots,rules,h)
    # current grant, qualified pose, broker callback, independent local duty.
    rules=[Rule(0,(2,),0,0),Rule(1,(0,),0,0),Rule(2,(1,),1,0),Rule(3,(),2,0)]
    assert solve(4,{},rules)==(None,None,None,2)
    for t in (3,6):assert solve(4,{0:t},rules)==(t,t,t,2)
    # Delay opening the observed dispatch resource; no bare logical promise substitutes for it.
    delayed=[r if r.output!=2 else Rule(2,(1,),9,0) for r in rules]
    assert solve(4,{0:3},delayed)==(3,3,9,2)
    print("1500 exact label-setting and recurrence vs time-expanded facts; causal order checked")
def join(path):
    # Native observations are separate from authored authority and capacity.
    pattern=r"([0-4]) callback (-?\d+) old (\d+) independent (\d+) timely ([01]) budget refusal (-?\d+)"
    seen=set()
    for line in open(path,encoding="utf-8"):
        m=fullmatch(pattern,line.strip())
        assert m is not None
        arm,callback,old,side,ok,refusal=map(int,m.groups())
        assert arm not in seen
        seen.add(arm)
        roots=[{}, {0:3}, {0:6}, {}, {0:3}][arm]
        release=max(1,old+9) if arm==4 else 1
        rules=[Rule(0,(2,),0,0),Rule(1,(0,),0,0),Rule(2,(1,),release,0),Rule(3,(),2,0)]
        ans=efficient(4,roots,rules)
        direct=steps(4,roots,rules,9)
        native=(None if callback<0 else callback, side)
        assert (ans[2],ans[3])==(direct[2],direct[3])==native
        assert bool(ok)==(ans[2] is not None and ans[2]<=4)
        assert refusal==(3 if arm==4 else -1)
    assert seen==set(range(5))
    print("both causal checkers match native delivery and deadline in all five arms")

if __name__=="__main__":
    if len(sys.argv)==1:run()
    else:join(sys.argv[1])
