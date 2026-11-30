"""Exact certification of the compact OR circuit LP, with full-joint reference."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

def assignments(symbols):
    for vs in product(range(2),repeat=len(symbols)):
        yield dict(zip(symbols,vs))

def law_bags(rows,bags):
    return [{values:sum((p for x,p in rows if tuple(x[i] for i in b)==values),F(0))
             for values in product(range(2),repeat=len(b))} for b in bags]

def certified(cols,eq,rhs,obj):
    a=lil_matrix((len(eq),len(cols)),dtype=np.int8)
    for j,ts in enumerate(eq):
        for i,x in ts.items():a[j,i]=x
    a=a.tocsr(); b=np.array(list(map(float,rhs)))
    ans=linprog(obj,A_eq=a,b_eq=b,bounds=(0,None),method="highs")
    assert ans.success,ans.message
    x=[F(float(v)).limit_denominator(10**7) for v in ans.x]
    y=[F(float(v)).limit_denominator(10**7) for v in ans.eqlin.marginals]
    assert min(x)>=0
    assert all(sum(x[i]*z for i,z in ts.items())==q for ts,q in zip(eq,rhs))
    ay=[F(0)]*len(cols)
    for ts,s in zip(eq,y):
        for i,z in ts.items():ay[i]+=s*z
    assert all(u<=v for u,v in zip(ay,obj))
    outcome=sum(u*v for u,v in zip(x,obj))
    assert outcome==sum(u*v for u,v in zip(y,rhs))
    return outcome

def sane(bags,parents):
    assert len(parents)==len(bags) and parents[0] is None
    assert all(0<=p<i for i,p in enumerate(parents) if i)
    assert all(0<len(b)==len(set(b)) and min(b)>=0 for b in bags)
    marks=set()
    for i,b in enumerate(bags):
        above=set(bags[parents[i]]) if i else set()
        assert marks.intersection(b)<=above,"running intersection required"
        marks.update(b)
    assert marks==set(range(len(marks)))
    ch=[[] for b in bags]
    for i,p in enumerate(parents):
        if i:ch[p].append(i)
    assert all(len(c)<=2 for c in ch)
    return ch

def bounds(bags,parents,tables,kind="compact",capture=False,forbidden=None):
    ch=sane(bags,parents)
    n=1+max(i for b in bags for i in b)
    eq=[];rhs=[]
    forbidden=forbidden or {}
    def allowed(d,k):
        return tuple(d[s] for s in bags[k]) not in forbidden.get(k,())
    if kind=="compact":
        ports=[tuple(b)+tuple(n+j for j in ch[i])+(n+i,) for i,b in enumerate(bags)]
        cells=[[d for d in assignments(b) if allowed(d,i) and d[n+i]==int(any(d[v] for v in b[:-1]))]
               for i,b in enumerate(ports)]
    elif kind=="full":
        ports=[tuple(range(n))];cells=[[d for d in assignments(ports[0]) if all(allowed(d,k) for k in forbidden)]]
    else:raise ValueError(kind)
    cols=[(i,d) for i,cell in enumerate(cells) for d in cell]
    assert len(bags)==len(tables)
    index=[[] for _ in cells]
    for i,(j,d) in enumerate(cols):index[j].append((i,d))
    def grouped(js,vars,signed=(1,)):
        g=defaultdict(dict)
        for j,sign in zip(js,signed):
            for i,d in index[j]:g[tuple(d[s] for s in vars)][i]=sign
        return g
    for k,(b,t) in enumerate(zip(bags,tables)):
        j=k if kind=="compact" else 0
        if t is None:
            eq.append({i:1 for i,d in index[j]})
            rhs.append(F(1)); continue
        assert set(t)==set(product(range(2),repeat=len(b))) and sum(t.values())==1 and min(t.values())>=0
        g=grouped((j,),b)
        for v,p in t.items():
            eq.append(g[v]); rhs.append(p)
    if kind=="compact":
        for k,p in enumerate(parents):
            if p is None:continue
            sep=sorted(set(ports[k]).intersection(ports[p]))
            assert n+k in sep
            for v,row in grouped((p,k),sep,(1,-1)).items():
                eq.append(row);rhs.append(F(0))
        obj=[int(j==0 and d[n]) for j,d in cols]
    else:
        obj=[int(any(d.values())) for j,d in cols]
    return (certified(cols,eq,rhs,obj),-certified(cols,eq,rhs,[-x for x in obj]),len(cols)) if capture else (certified(cols,eq,rhs,obj),-certified(cols,eq,rhs,[-x for x in obj]))

def example(n,kind="compact"):
    bs=[(i,i+1) for i in range(n-1)]
    ps=[None,*range(len(bs)-1)]
    ts=[dict.fromkeys(product(range(2),repeat=2),F(1,4)) for b in bs]
    return bounds(bs,ps,ts,kind,True)

def main():
    r=np.random.default_rng(454)
    base=[((0,1),(1,2)),((0,1),(0,2),(1,3)),((0,1,2),(1,3),(0,4),(3,5,6))]
    pars=[(None,0),(None,0,0),(None,0,0,1)]
    for bs,ps in zip(base,pars):
        n=1+max(i for b in bs for i in b)
        ws=list(product(range(2),repeat=n))
        for _ in range(16):
            v=r.integers(0,4,size=len(ws))
            rows=[(x,F(int(k),int(sum(v)))) for x,k in zip(ws,v)]
            tbl=law_bags(rows,bs)
            assert bounds(bs,ps,tbl)==bounds(bs,ps,tbl,"full")
    print("48 complete-joint comparisons, both LP ends certified in exact rational arithmetic")
    print("64 hazards, each adjacent pair uniform:",example(64))
if __name__=="__main__":main()
