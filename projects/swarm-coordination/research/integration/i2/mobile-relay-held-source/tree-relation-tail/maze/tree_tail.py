"""Exact max-suffix query for native source constraints that really form a tree."""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from random import Random

@dataclass(frozen=True)
class Local:
    version:int
    rows:tuple  # (id, ((receive cut, accepted nonnegative integer charge),...))

@dataclass(frozen=True)
class Edge:
    version:int
    parent_version:int
    child_version:int
    pairs:frozenset

class Tree:
    def __init__(self,parent,local,edges):
        self.parent=parent
        self.local=local
        self.edges={}
        self.adj={}
        self.count=0
        assert set(parent)==set(local) and len(parent)==len(edges)+1
        roots=[v for v,p in parent.items() if p is None]
        assert len(roots)==1
        self.root=roots[0]
        self.children={v:[] for v in parent}
        for v,p in parent.items():
            seen=set()
            x=v
            while x!=self.root:
                assert x not in seen
                seen.add(x)
                x=parent[x]
            if p is not None:self.children[p].append(v)
        self.local_keys={v:dict(rec.rows) for v,rec in local.items()}
        for v,r in self.local_keys.items():
            assert len(r)==len(local[v].rows)
            assert all(type(w) is int and w>=0 for row in r.values() for _,w in row)
        self.memo={}
        for v,edge in edges.items():self.put(v,edge)

    def put(self,v,e):
        p=self.parent[v]
        assert p is not None
        assert (e.parent_version,e.child_version)==(self.local[p].version,self.local[v].version)
        assert all(a in self.local_keys[p] and b in self.local_keys[v] for a,b in e.pairs)
        old=self.edges.get(v)
        if old is not None:
            assert e.version>old.version
        self.edges[v]=e
        forward={}
        for a,b in e.pairs:forward.setdefault(a,[]).append(b)
        self.adj[v]=forward
        # Messages at v summarize only downward edges. Updating its link
        # can change p and ancestors, not the factors below v.
        while p is not None:
            self.memo.pop(p,None)
            p=self.parent[p]

    def rows_at(self,v,c):
        node=self.memo.setdefault(v,{})
        if c in node:return node[c]
        vals={}
        for a,charges in self.local_keys[v].items():
            value=sum(n for t,n in charges if t>=c)
            for j in self.children[v]:
                other=self.rows_at(j,c)
                options=[other[b] for b in self.adj[j].get(a,()) if b in other]
                if not options:break
                value+=max(options)
            else:vals[a]=value
        self.count+=1
        node[c]=vals
        return vals

    def peaks(self,c):
        return max(self.rows_at(self.root,c).values(),default=None)

    def boundary(self,headroom):
        assert type(headroom) is int and headroom>=0
        cuts={t for table in self.local_keys.values() for charges in table.values() for t,w in charges if w}
        if self.peaks(float("-inf")) is None:return False,None
        returns=[t for t in cuts if self.peaks(t)>headroom]
        return True,max(returns,default=None)

def brute(parent,local,edges,c):
    order=list(parent)
    tables={k:dict(x.rows) for k,x in local.items()}
    totals=[]
    for row in product(*(tables[v] for v in order)):
        x=dict(zip(order,row))
        if all((x[parent[v]],x[v]) in e.pairs for v,e in edges.items()):
            totals.append(sum(w for v in order for t,w in tables[v][x[v]] if t>=c))
    return max(totals,default=None)

def controls():
    rng=Random(7493)
    comparisons=0
    for n in range(2,8):
        for trial in range(60):
            par={0:None,**{i:rng.randrange(i) for i in range(1,n)}}
            loc={i:Local(5,tuple((j,tuple((Q(rng.randrange(10),4),rng.randrange(4))
                 for _ in range(rng.randrange(3)))) for j in range(3))) for i in par}
            bind=lambda generation:Edge(generation,5,5,frozenset((a,b)
                 for a,b in product(range(3),repeat=2) if rng.random()<.7))
            ed={i:bind(2) for i in par if i}
            t=Tree(par,loc,ed)
            for phase in (0,1):
                before=t.count
                for c in map(lambda k:Q(k,4),range(11)):
                    assert t.peaks(c)==brute(par,loc,ed,c)
                    comparisons+=1
                if phase==0:
                    assert t.count-before<=11*n
                    child=rng.randrange(1,n)
                    e=bind(3)
                    ed[child]=e;t.put(child,e)
                else:
                    depth=0
                    p=par[child]
                    while p is not None:
                        depth+=1;p=par[p]
                    assert t.count-before<=11*depth
    base ={0:None,1:0}
    case={v:Local(5,((0,()),(1,((Q(2),1),)))) for v in base}
    # Empty joint support is not a zero-byte schedule, and a rejected
    # edit cannot mutate the existing binding.
    empty=Tree(base,case,{1:Edge(1,5,5,frozenset())})
    assert empty.boundary(1)==(False,None)
    for bad in (Edge(1,5,5,frozenset()),Edge(2,5,6,frozenset()),
                Edge(2,5,5,frozenset(((0,2),)))):
        try:empty.put(1,bad)
        except AssertionError:pass
        else:raise AssertionError("bad edge accepted")
        assert empty.boundary(1)==(False,None)
    # Pairwise projections of global even parity contain both symbols in
    # every combination. Their natural join adds (1,1,1), never actual.
    par={0:None,1:0,2:1}
    loc={i:Local(5,((0,()),(1,((Q(2),1),)))) for i in par}
    full=Edge(8,5,5,frozenset(product(range(2),repeat=2)))
    assert Tree(par,loc,{1:full,2:full}).peaks(Q(2))==3
    assert max(sum(bits) for bits in product(range(2),repeat=3) if sum(bits)%2==0)==2
    # A compact tree (tautological edges between pairs) whose full support
    # needs 2^m singleton rectangles over individual owner's variables.
    for m in range(1,7):
        par={0:None,**{i:i-1 for i in range(1,2*m)}}
        loc={i:Local(5,((0,()),(1,((Q(2),i+1),)))) for i in par}
        eq=Edge(1,5,5,frozenset(((0,0),(1,1))))
        assert Tree(par,loc,{i:eq if i%2 else full for i in par if i}).peaks(Q(2))==m*(2*m+1)
    print(comparisons,"tree messages and localized edge edits agree with exhaustive joined schedules")

if __name__=='__main__':controls()
