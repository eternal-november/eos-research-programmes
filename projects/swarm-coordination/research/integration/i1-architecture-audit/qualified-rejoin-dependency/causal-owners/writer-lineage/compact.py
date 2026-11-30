"""Topology-only precedences, qualified by exclusive monotone per-key issuers."""
from collections import defaultdict,deque
from dataclasses import dataclass
from lineage_index import R,BASE,update

@dataclass(frozen=True)
class Ranked:
    raw:R
    rank:int
    parents:tuple
    @property
    def at(self):return self.raw.key,self.rank
    @classmethod
    def read(cls,row):
        return cls(R.raw(row),row[9],tuple(map(tuple,row[10])))

class Compact:
    def __init__(self,budget=8):
        self.state=dict(BASE)
        self.latest={k:0 for k in BASE}
        self.pending={};self.need={};self.block=defaultdict(set)
        self.budget=budget
    def add(self,r):
        k,t=r.at
        assert k in self.latest and t>0
        assert t==1 or (k,t-1) in r.parents
        if self.latest[k]>=t:return "historical only"
        if r.at in self.pending:
            assert self.pending[r.at]==r
            return
        absent={p for p in r.parents if self.latest[p[0]]<p[1]}
        if absent and len(self.pending)>=self.budget:return "retry"
        self.pending[r.at]=r;self.need[r.at]=absent
        for p in absent:self.block[p].add(r.at)
        q=deque(() if absent else (r.at,))
        while q:
            x=q.popleft()
            v=self.pending.pop(x);assert not self.need.pop(x)
            key,phase=x
            assert phase==self.latest[key]+1
            update(self.state,v.raw)
            self.latest[key]=phase
            for child in self.block.pop(x,()):
                self.need[child].remove(x)
                if not self.need[child]:q.append(child)
