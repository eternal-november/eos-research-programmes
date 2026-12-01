"""Finite guarantee antichains from an explicitly supplied environment."""
from collections import defaultdict
from dataclasses import dataclass,replace
from functools import lru_cache
from itertools import product
from math import comb
from random import Random

def maximal(rows):
    q=frozenset(rows)
    return frozenset(x for x in q if not any(x<y for y in q))

def guarantee(model,root,horizon):
    @lru_cache(None)
    def solve(B,t):
        if t==horizon:
            return frozenset({frozenset.intersection(*(model.credited(s) for s in B))})
        choices=[]
        for a in model.menu(t):
            cells=defaultdict(set)
            for s in B:
                allowed=model.next(s,a)
                if not allowed or any(not model.safe(u) for u in allowed):break
                for u in allowed:cells[model.view(u)].add(u)
            else:
                alternatives=tuple(solve(frozenset(xs),t+1) for xs in cells.values())
                if alternatives:
                    for cell_options in product(*alternatives):
                        choices.append(frozenset.intersection(*cell_options))
        return maximal(choices)
    assert root and all(model.safe(s) for s in root)
    assert len(set(map(model.view,root)))==1
    return solve(frozenset(root),0)

def verify_direct(model,root,horizon):
    # Independently assign a choice function to all *visible histories*
    # reachable even under alternatives. Enumerate when tiny.
    nodes={}; finals={}
    def visit(B,obs):
        t=len(obs)
        if t==horizon:
            finals[obs]=frozenset.intersection(*(model.credited(s) for s in B))
            return
        if obs in nodes:raise AssertionError("different contexts aliased")
        native={}
        for a in model.menu(t):
            perworld=[model.next(s,a) for s in B]
            if any(not x or any(not model.safe(u) for u in x) for x in perworld):continue
            labels={model.view(u) for arr in perworld for u in arr}
            pointers=[]
            for label in labels:
                following=frozenset(u for arr in perworld for u in arr if model.view(u)==label)
                ptr=obs+((a,label),)
                visit(following,ptr)
                pointers.append(ptr)
            native[a]=tuple(pointers)
        nodes[obs]=native
    visit(frozenset(root),())
    def language(obs):
        if obs in finals:return (finals[obs],)
        # Every complete assignment along the reached branch family.
        raw=[]
        for c in nodes[obs].values():
            for contracts in product(*(language(x) for x in c)):
                raw.append(frozenset.intersection(*contracts))
        return tuple(raw)
    return maximal(language(()))

@dataclass(frozen=True)
class World:
    # System law, not an observation. Removal is stipulated, never enacted.
    H:str
    S:str="base"
    read:str=""
    done:frozenset=frozenset({"old report"})
    safe_now:bool=True

class Given:
    states=tuple(World(h) for h in ("removed-and-clear","occupied-still","occupied-moving"))
    def safe(self,s):return s.safe_now
    def view(self,s):return s.S,s.read,s.done
    def credited(self,s):return s.done
    def menu(self,t):
        return ("wait","around","short","inspect","diagnostic") if t==0 else ("wait","survey","diagnostic","short-survey")
    def next(self,s,a):
        def earn(q):return replace(s,done=s.done|{q})
        if a=="wait":return (s,)
        if a=="around" and s.S=="base":return (replace(s,S="circuit"),)
        if a=="inspect" and s.S=="base":
            return (replace(s,read="clear" if s.H=="removed-and-clear" else "occupied"),)
        if a=="short" and s.S=="base":
            if s.H!="removed-and-clear":return (replace(s,safe_now=False),)
            return (replace(earn("survey"),S="near"),)
        if a=="diagnostic":return (earn("diagnostic"),)
        if a=="survey" and s.S=="circuit":return (earn("survey"),)
        if a=="short-survey" and s.read=="clear":
            return (earn("survey"),)
        return ()

@dataclass(frozen=True)
class Credit:
    n:int
    used:frozenset=frozenset()

class Lot:
    def __init__(self,n):self.n=n
    def safe(self,s):return True
    def view(self,s):return s.used
    def credited(self,s):return s.used
    def menu(self,t):return range(self.n)
    def next(self,s,a):return (replace(s,used=s.used|{a}),) if a not in s.used else ()

class Finite:
    def __init__(self,rng):
        self.triples={(s,a):tuple(d for d in range(5) if rng.randrange(4)==0)
                      for s,a in product(range(5),range(3))}
        self.legal=(True,True,True,True,False)
        self.obs=(0,0,1,2,1)
        self.result=tuple(frozenset(x for x in range(4) if rng.randrange(2)==0) for s in range(5))
    def safe(self,s):return self.legal[s]
    def view(self,s):return self.obs[s]
    def credited(self,s):return self.result[s]
    def menu(self,t):return range(3)
    def next(self,s,a):return self.triples[s,a]

def mixed_checks():
    rng=Random(177)
    for _ in range(180):
        m=Finite(rng)
        assert guarantee(m,(0,1),3)==verify_direct(m,(0,1),3)
    print("180 finite nondeterministic models agree with exhaustive visible-history policies")

def main():
    g=Given()
    row=lambda *xs:frozenset(xs)
    expected=frozenset({row("old report","diagnostic"),row("old report","survey")})
    assert guarantee(g,g.states,2)==verify_direct(g,g.states,2)==expected
    assert guarantee(g,g.states[:1],2)==frozenset({row("old report","survey","diagnostic")})
    # The safe two-step bypass is the same visible policy, even though
    # the supplied model permits loss and continued activity on a
    # different protected footprint in indistinguishable actual worlds.
    for world in g.states:
        u,=g.next(world,'around')
        v,=g.next(u,'survey')
        assert v.safe_now and v.done==row("old report","survey")
        assert v.H==world.H and "verified stop" not in v.done
    assert g.states[0].H=="removed-and-clear"
    for n,k in ((6,3),(8,4),(10,5)):
        assert len(guarantee(Lot(n),(Credit(n),),k))==comb(n,k)
    mixed_checks()
    print("same supplied possible futures: one safe mission floor, one incomparable auxiliary floor")
    print("all mission duties can finish despite a stipulated loss; silence earns no stop evidence")
    print("6/3, 8/4 and 10/5 one-slot models: 20, 70 and 252 incomparable maximal guarantees")

if __name__=='__main__':main()
