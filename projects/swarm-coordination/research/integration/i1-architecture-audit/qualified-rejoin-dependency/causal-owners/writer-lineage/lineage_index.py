"""Immutable ordered per-key lineages atop independent causal arrivals."""
from collections import defaultdict,deque
from dataclasses import dataclass
from base_index import START

@dataclass(frozen=True)
class R:
    actor:str
    n:int
    key:str
    old:str
    new:str
    needs:tuple
    prev:tuple|None
    act:str
    grantee:str
    @property
    def tag(self):return self.actor,self.n
    @classmethod
    def raw(cls,r):
        return cls(*r[:5],tuple(map(tuple,r[5])),tuple(r[6]) if r[6] else None,*r[7:9])

BASE={"O":("A","P",None,None),"S":("B","Far",None,None),"I":("D","Base",None,None)}

def update(rows,q):
    who,res,stamp,fence=rows[q.key]
    assert (res,stamp)==(q.old,q.prev)
    if stamp is not None:assert stamp in q.needs
    if q.act in {"change","rejoin"}:
        assert who==q.actor and fence is None and not q.grantee
    elif q.act=="seal":
        assert who==q.actor and fence is None and q.new==res
        assert q.grantee and q.grantee!=who
        fence=q.grantee
    else:
        assert q.act=="take" and fence==q.actor and who!=q.actor and not q.grantee
        who=q.actor;fence=None
    rows[q.key]=(who,q.new,q.tag,fence)

class View:
    def __init__(self):
        self.rows=dict(BASE);self.head=defaultdict(int);self.records={}
        self.waiting=defaultdict(set);self.left={}
        self.edits=0;self.writes=[]
    def restore(self,r):
        assert r.n>=1 and (r.n==1 or (r.actor,r.n-1) in r.needs)
        if r.tag in self.records:
            assert self.records[r.tag]==r
            return
        assert len(set(r.needs))==len(r.needs)
        self.records[r.tag]=r
        needs={p for p in r.needs if self.head[p[0]]<p[1]}
        self.left[r.tag]=needs
        for p in needs:self.waiting[p].add(r.tag)
        work=deque(() if needs else (r.tag,))
        while work:
            e=work.popleft()
            assert not self.left.pop(e)
            q=self.records[e]
            assert q.n==self.head[q.actor]+1
            update(self.rows,q)
            self.head[q.actor]=q.n
            if q.old!=q.new:
                self.edits+=int(bool(q.old))+int(bool(q.new))
                self.writes.append((q.tag,{s for s in (q.old,q.new) if s}))
            for t in self.waiting.pop(e,[]):
                self.left[t].remove(e)
                if not self.left[t]:work.append(t)
    def ready(self,heads):return all(self.head[a]==n for a,n in heads.items())

def compare_whole(rs):
    """Reconstruct downset by scans, then fold each key along its own chain."""
    shown={r.tag:r for r in rs}
    old=None
    while old!=set(shown):
        old=set(shown)
        shown={e:r for e,r in shown.items() if set(r.needs)<=old}
    expected=dict(BASE)
    for key in expected:
        span={r.prev:r for r in shown.values() if r.key==key}
        assert len(span)==sum(r.key==key for r in shown.values())
        while expected[key][2] in span:
            update(expected,span.pop(expected[key][2]))
        assert not span
    return expected,set(shown)
