"""Checked local-amendment re-use of exact directed separator messages."""
from dataclasses import dataclass
import factors as F

@dataclass(frozen=True)
class Query:
    restrict:tuple=()
    terms:tuple=()  # (designated bag index, bit or numeric field, multiplier, constant)

class Memo:
    def __init__(self):
        self.saved={}
        self.visits=0

    def evaluate(self,t,q):
        if not t.validated:raise ValueError("unqualified cover")
        obs=dict(q.restrict)
        if len(obs)!=len(q.restrict) or not set(obs)<=t.variables:raise ValueError("invalid observation")
        factors={}
        for i,field,mult,offset in q.terms:
            if i not in t.adj or field not in t.bags[i].names:raise ValueError("unowned term")
            factors.setdefault(i,[]).append((field,mult,offset))
        self.visits=0
        def send(i,p):
            b=t.bags[i]
            sep=tuple(x for x in b.names if p is not None and x in t.bags[p].names)
            children=[send(j,i) for j in sorted(t.adj[i]) if j!=p]
            local=tuple((k,obs[k]) for k in b.names if k in obs)
            weight=tuple(factors.get(i,[]))
            key=(b,sep,local,weight,tuple(k for k,_ in children))
            old=self.saved.get(key)
            if old is not None:return key,old
            table={}
            for r in b.rows:
                self.visits+=1
                a=dict(zip(b.names,r))
                if any(a[k]!=v for k,v in local):continue
                n=1;v=sum(a[f]*m+c for f,m,c in weight)
                for k,m in children:
                    y=m.get(tuple(a[x] for x in k[1]))
                    if y is None:n=0;break
                    n*=y[0];v+=y[1]
                if n:
                    anchor=tuple(a[k] for k in sep)
                    old=table.get(anchor)
                    table[anchor]=(old[0]+n,max(old[1],v)) if old else (n,v)
            self.saved[key]=table
            return key,table
        return send(0,None)[1].get((),(0,None))
