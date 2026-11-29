"""Independent exact-size reference with cross-report-contingent prices/allocations."""
from itertools import product
from collections import defaultdict
import numpy as np
from scipy.sparse import lil_matrix
from scipy.optimize import milp,Bounds,LinearConstraint
from envelope import ndef,flip,C,V,LOHI

def solve(n,k,robust):
    profiles=list(product(range(4),repeat=n))
    ix={r:i for i,r in enumerate(profiles)}
    M=8
    last=4*n*len(ix); size=last+1
    upper=np.full(size,np.inf); lower=np.zeros(size)
    integral=np.zeros(size)
    cons=[]
    def vars(r,i):
        pos=4*(n*ix[r]+i)
        return pos,pos+1,pos+2,pos+3
    def bound(a,b):cons.append((a,b))
    for r in profiles:
        summed={last:-1}
        true=ndef(r)<=k
        for j,z in enumerate(r):
            x,p,q,h=vars(r,j)
            integral[x]=1;upper[x]=1
            bound({p:1,x:-M},0);bound({q:1,x:-M},0)
            bound({q:1,p:-1,h:-1},0)
            summed[h]=1
            value,cost=V[z%2],C[z//2]
            if true:
                xeff=int(value>cost)
                lower[x]=xeff;upper[x]=xeff
                bound({p:1,x:-value},0);bound({q:-1,x:cost},0)
            if true or robust:
                xx,pp,_,_=vars(flip(r,j,1),j)
                aa,_,qq,_=vars(flip(r,j,0),j)
                bound({x:-value,p:1,xx:value,pp:-1},0)
                bound({x:cost,q:-1,aa:-cost,qq:1},0)
        bound(summed,0)
    A=lil_matrix((len(cons),size))
    for i,(a,b) in enumerate(cons):
        for j,l in a.items():A[i,j]=l
    b=np.array([y for _,y in cons])
    objective=np.zeros(size);objective[last]=1
    out=milp(c=objective,integrality=integral,bounds=Bounds(lower,upper),
             constraints=LinearConstraint(A.tocsc(),-np.inf,b))
    assert out.success,out
    # Independently check primal witness against compiled rows; analytic
    # lower bound in note does not rely on floating-point solver optimality.
    assert max(A@out.x-b)<1e-7 and max(abs(out.x[integral==1]-np.round(out.x[integral==1])))<1e-7
    return round(out.fun,6)

if __name__=="__main__":
    for n in (1,2,3):
        for k in range(n+1):
            assert solve(n,k,False)==k
            assert solve(n,k,True)==min(n,k+1)
    print("18 cross-report contingent mixed-integer references agree")
