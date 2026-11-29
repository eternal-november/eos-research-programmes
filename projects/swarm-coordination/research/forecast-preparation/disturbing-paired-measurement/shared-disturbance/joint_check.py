from bridge import B,interval
from itertools import product
from fractions import Fraction as F

def counts(n):
    for x,y,z in product(range(n+1),repeat=3):
        w=n-x-y-z
        if w>=0:yield (x,y,z,w)

def table(pop):
    S={(0,0,0,0,0,0)}
    for a,b in pop:
        S={(m+x,n+y,h+x*y,u+(a!=x),v+(b!=y),w+((a,b)!=(x,y)))
           for m,n,h,u,v,w in S for x,y in B}
    out={}
    for m,n,h,u,v,w in S:out.setdefault((m,n,h),[]).append((u,v,w))
    return out

N=3
cn=0
for Q in counts(N):
    sp=[o for o,num in zip(B,Q) for _ in range(num)]
    dx=table(sp+sp)
    for P in counts(N):
        m,n,h=P[2]+P[3],P[1]+P[3],P[3];q,r,s=Q[2]+Q[3],Q[1]+Q[3],Q[3]
        tv=sum(abs(x-y) for x,y in zip(P,Q))//2
        sc=lambda i:F(i,N)
        for e,f,g in product(range(N+1),repeat=3):
            pt=interval(*map(sc,(m,n,q,r,s,e,f)))
            pred=pt is not None and pt[0]<=sc(h)<=pt[1] and tv<=g
            direct=any(u<=2*e and v<=2*f and w<=2*g for u,v,w in dx[(2*m,2*n,2*h)])
            assert pred==direct,(P,Q,e,f,g)
            cn+=1
print(cn,'joint+coordinate exact transport comparisons')

# Physical support obstruction. Calibrated population has a scarce
# middle state; forbidden direct 00->11 makes 2 movements compulsory.
Q=[(0,0),(0,1),(1,1),(1,1)]
admitted={(B[i],B[i]) for i in range(4)}|{(B[0],B[1]),(B[1],B[3])}
goal=sorted([(0,1),(1,1),(1,1),(1,1)])
matches=[]
for targets in product(B,repeat=len(Q)):
    if sorted(targets)!=goal or any((a,b) not in admitted for a,b in zip(Q,targets)):
        continue
    matches.append(tuple(sum(a!=b for a,b in zip(s,t))
                         for s,t in zip(zip(*Q),zip(*targets)))+
                   (sum(a!=b for a,b in zip(Q,targets)),))
assert matches==[(1,1,2)]
print('restricted supported kernel needs disturbance 1/2, while total variation is 1/4')
