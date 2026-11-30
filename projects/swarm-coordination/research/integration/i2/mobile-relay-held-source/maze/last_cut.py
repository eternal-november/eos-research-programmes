from bifurcation import *
A=(0,0);B=(2,6)
PANELS=(((0,0),(0,1)),((0,0),(1,0)))
out={q:back(q,(),B) for q in nodes if q!=B}
ret=[back(A,mask(x),B) for x in PANELS]
V=[p for p in nodes if p not in (A,B) and not block(p,B,walls,Q(0))
                 and sum((a-b)**2 for a,b in zip(xy(p),xy(B)))<=25]
def choices(t,p,d):
    return sorted((t+out[p][q]+1+ret[d][q],q) for q in V if q in out[p] and q in ret[d]
             and t+out[p][q]+1<=17 and t+out[p][q]+1+ret[d][q]<=33)
rows=[(t,sorted((p,tuple(choices(t,p,d)[0] for d in range(2))) for p in out[A]
                if out[A][p]<=t and all(choices(t,p,d) for d in range(2)))) for t in range(17)]
u=[e for e in rows if e[1]]
assert [v[0] for v in u]==[0,1,2]
assert u[-1]==(2,[((2,0),((33,(4,6)),(27,(1,6))))])
assert not block(A,(2,0),walls,Q(0))
print(u)
