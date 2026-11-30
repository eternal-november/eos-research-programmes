"""Qualified tree-cover support and exact additive query reduction."""
from dataclasses import dataclass
from collections import defaultdict

@dataclass(frozen=True)
class R:
    names:tuple
    rows:frozenset

def project(names,full,goal):
    i=tuple(names.index(k) for k in goal)
    return R(goal,frozenset(tuple(r[j] for j in i) for r in full))

class Tree:
    def __init__(self,bags,edges):
        self.bags=tuple(bags);self.adj={i:set() for i in range(len(bags))}
        if len(edges)!=len(bags)-1:raise ValueError("not a tree")
        for a,b in edges:
            if a==b or b in self.adj[a]:raise ValueError("invalid edge")
            self.adj[a].add(b);self.adj[b].add(a)
        def walk(start,allowed):
            seen={start};queue=[start]
            for i in queue:
                for j in self.adj[i] & allowed - seen:
                    seen.add(j);queue.append(j)
            return seen
        if walk(0,set(self.adj))!=set(self.adj):raise ValueError("disconnected")
        self.variables=set().union(*(set(r.names) for r in bags))
        for v in self.variables:
            nodes={i for i,r in enumerate(bags) if v in r.names}
            if walk(min(nodes),nodes)!=nodes:raise ValueError("not running intersection")
        self.validated=False

    def reduce(self,observed=None,cost=None):
        """Return (number of histories, maximum weighted sum or None)."""
        observed={} if observed is None else observed
        cost={} if cost is None else cost
        if not set(observed)<=self.variables:raise ValueError("unknown observation")
        if not set(cost)<=set(self.adj):raise ValueError("unowned cost")
        def send(i,parent):
            bag=self.bags[i]
            sep=tuple(k for k in bag.names if parent is not None and k in self.bags[parent].names)
            children=[send(j,i) for j in self.adj[i] if j!=parent]
            ans={}
            for row in bag.rows:
                a=dict(zip(bag.names,row))
                if any(a[k]!=v for k,v in observed.items() if k in a):continue
                n=1
                c=cost[i](a) if i in cost else 0
                for keys,child in children:
                    hit=child.get(tuple(a[k] for k in keys))
                    if hit is None:n=0;break
                    n*=hit[0];c+=hit[1]
                if n:
                    key=tuple(a[k] for k in sep)
                    old=ans.get(key)
                    ans[key]=(old[0]+n,max(old[1],c)) if old else (n,c)
            return sep,ans
        return send(0,None)[1].get((),(0,None))

    def qualify(self,names,full):
        # Coverage-inclusion + exact join cardinality gives equality.
        if len(names)!=len(self.variables) or set(names)!=self.variables:
            return False
        rows=frozenset(full)
        if not rows or any(len(r)!=len(names) for r in rows):return False
        for b in self.bags:
            if not project(names,rows,b.names).rows<=b.rows:return False
        return self.reduce()[0]==len(rows)

    def bound(self,observed,cost):
        if not self.validated:raise ValueError("unqualified joint cover")
        return self.reduce(observed,cost)

def install(names,full,scopes,edges):
    full=frozenset(full)
    t=Tree([project(names,full,s) for s in scopes],edges)
    if not t.qualify(names,full):raise ValueError("lossy source cover")
    t.validated=True
    return t
