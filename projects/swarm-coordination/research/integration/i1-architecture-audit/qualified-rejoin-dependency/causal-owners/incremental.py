"""Causal new-edge discovery without installing a projection of a missing past."""
from collections import defaultdict,deque
from dataclasses import dataclass

@dataclass(frozen=True)
class Event:
    src:str
    seq:int
    key:str
    old:str
    new:str
    deps:tuple
    @property
    def id(self):return (self.src,self.seq)
    @classmethod
    def from_raw(cls,x):
        a,b,c,d,e,f=x
        return cls(a,b,c,d,e,tuple(tuple(p) for p in f))

START={"O":"P","S":"Far","I":"Base"}
AUTH={"A":"O","B":"S"}

class Index:
    def __init__(self,base=START,owned=AUTH, *, retire=False, budget=None):
        self.forward=dict(base)
        self.inverse=defaultdict(set)
        for e,k in base.items():
            if k:self.inverse[k].add(e)
        self.owned=owned
        self.retire=retire
        self.budget=budget
        self.peak=0
        self.handover_checks=0
        self.head=defaultdict(int)
        self.wait=defaultdict(set)
        self.missing={}
        self.records={}
        self.touched=[]
        self.notices=self.parent_checks=self.publications=self.edge_edits=0
    def add(self,r):
        self.notices+=1
        assert self.owned[r.src]==r.key and r.seq>0
        assert r.seq==1 or (r.src,r.seq-1) in r.deps
        # The bounded receiver assumes immutable qualified owners and a
        # topology-only consumer. An earlier history audit is a different API.
        if self.retire and r.seq<=self.head[r.src]:return
        if r.id in self.records:
            assert self.records[r.id]==r
            return
        un=set()
        for a,b in r.deps:
            self.parent_checks+=1
            if self.head[a]<b:un.add((a,b))
        if self.budget is not None and un and len(self.missing)>=self.budget:
            # Rejected alternate receives are not composed: a sender must
            # retry, or this recurrence's liveness premise has failed.
            return "needs retransmission"
        self.records[r.id]=r
        self.missing[r.id]=un
        self.peak=max(self.peak,len(self.missing))
        for p in un:self.wait[p].add(r.id)
        ready=deque([r.id] if not un else [])
        while ready:
            i=ready.popleft()
            x=self.records[i]
            assert not self.missing.pop(i)
            assert self.head[x.src]+1==x.seq and self.forward[x.key]==x.old
            self.forward[x.key]=x.new
            affected=frozenset(z for z in (x.old,x.new) if z)
            if not self.retire:self.touched.append((x.id,affected))
            else:self.last=(x.id,affected)
            if x.old:self.inverse[x.old].remove(x.key);self.edge_edits+=1
            if x.new:self.inverse[x.new].add(x.key);self.edge_edits+=1
            self.publications+=1
            self.head[x.src]=x.seq
            if self.retire:self.records.pop(i)
            for child in self.wait.pop(i,()):
                self.handover_checks+=1
                self.missing[child].remove(i)
                if not self.missing[child]:ready.append(child)
    def closed(self,heads,owners):
        # Evidence only at qualified advertised heads; no latest-from-silence.
        return all(self.head[a]==heads[a] for a in owners)
    def component(self,k):return tuple(sorted(self.inverse[k]))

def whole(records,base=START,prior=()):
    state=dict(base);seen=set(prior)
    pending={r.id:r for r in records}
    scans=0
    while True:
        ready=[]
        for r in pending.values():
            scans+=1
            if set(r.deps)<=seen:ready.append(r)
        if not ready:break
        for r in ready:
            assert state[r.key]==r.old
            state[r.key]=r.new
            pending.pop(r.id);seen.add(r.id)
    return state,seen,scans
