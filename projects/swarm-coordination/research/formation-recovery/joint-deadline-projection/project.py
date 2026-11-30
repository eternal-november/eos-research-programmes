"""Project a jointly closed terminal difference relation across speed boxes."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import subprocess
from scipy.optimize import linprog

def closure(n, rows):
    D=[[None]*n for _ in range(n)]
    for i in range(n):D[i][i]=0
    for i,j,v in rows:
        if D[i][j] is None or v<D[i][j]:D[i][j]=v
    for k,i,j in product(range(n),repeat=3):
        if D[i][k] is None or D[k][j] is None:continue
        v=D[i][k]+D[k][j]
        if D[i][j] is None or v<D[i][j]:D[i][j]=v
    return None if any(D[i][i]<0 for i in range(n)) else D

def project(D,x,s,M):
    if D is None:return None
    return [(i,j,D[i][j]+(s[i]+s[j])*M-(x[j]-x[i]),s[i]+s[j])
            for i,j in product(range(len(x)),repeat=2) if i!=j and D[i][j] is not None]

def construct(D,x,s,M):
    q=project(D,x,s,M)
    if q is None or any(h<0 for _,_,h,_ in q):return None
    lo=[a-b*M for a,b in zip(x,s)];hi=[a+b*M for a,b in zip(x,s)]
    return [min(hi[i]+D[i][j] for i in range(len(x)) if D[i][j] is not None)
            for j in range(len(x))]

def direct(rows,x,s,M):
    a=[];b=[]
    for i,j,v in rows:
        z=[0]*len(x);z[i]=-1;z[j]=1;a.append(z);b.append(float(v))
    ranges=[(float(p-q*M),float(p+q*M)) for p,q in zip(x,s)]
    return linprog([0]*len(x),A_ub=a,b_ub=b,bounds=ranges,method='highs').success

def active(D,x,s,M):
    q=project(D,x,s,M)
    assert q is not None
    out=[]
    for i,j,h,K in q:
        if h:continue
        a=[0]*3; a[i]=-1;a[j]=1
        out.append((*a,-K))
    return out

def query(rows):
    w=''.join(str(len(r))+'\n'+''.join(' '.join(map(str,z))+'\n' for z in r) for r in rows)
    q=subprocess.check_output([Path(__file__).resolve().parent/'active'],input=w,text=True)
    return list(map(int,q.split()))

g=F(16,100);a=F(24,100);b=F(23,100)
old=[(1,0,-g),(2,1,-g),(0,1,F(42,100)),(1,2,F(42,100))]
Q1=old+[(0,1,a)];Q2=old+[(1,2,b)]; Q=Q1+Q2
D1,D2,D=map(lambda q:closure(3,q),(Q1,Q2,Q))
s=(1,1,1); x=(F(0),F(38,100),F(76,100))
# Each local forecast feasible, but a bound from concatenating their paths
# consumes the same middle motion twice.
assert construct(D1,x,s,F(1,10)) is not None and construct(D2,x,s,F(1,10)) is not None
assert construct(D,x,s,F(1,10)) is None and D[0][2]==F(47,100)
M=F(29,200);y=construct(D,x,s,M)
assert y==[M,F(77,200),F(123,200)]
assert query([active(D1,x,s,F(1,10))+active(D2,x,s,F(1,10)),active(D,x,s,M),
              [(-1,1,0,-2)],[(0,-1,1,-2)],[(-1,1,0,-2),(0,-1,1,-2)]])==[1,1,1,1,0]
assert M-F(1,1000)<M and construct(D,x,s,M-F(1,1000)) is None
count=0
for l,r,at,bt,frozen,h in product((32,38,41),(31,38,41),(15,24,32),(15,23,31),(0,1),(0,8,10,14,20)):
    p=tuple(F(z,100) for z in (0,l,l+r));ss=(1,0 if frozen else 1,1);M=F(h,100)
    q=old+[(0,1,F(at,100)),(1,2,F(bt,100))]
    z=construct(closure(3,q),p,ss,M)
    assert (z is not None)==direct(q,p,ss,M)
    if z:
        assert all(z[j]-z[i]<=v for i,j,v in q)
        assert all(abs(u-v)<=speed*M for u,v,speed in zip(z,p,ss))
    count+=1
print(count,'exact projected checks against full joint LP')
print('Author active-input checker accepts the untightened interior and the exact shared boundary')
print('Two individually feasible saturated constraints are jointly infeasible under the same input box')
print('Exact joint deadline .145; both separate deadlines can pass at .10')

# The late second appointment arrives after a committed interval. Both
# prefixes preserve the standing graph and pass the original continuation.
x=(F(0),F(38,100),F(76,100)); tau=F(1,20); T=F(29,200)
advance=(tau,x[1],x[2]-tau); still=x
path=Path(__file__).resolve().parent/'joined'
def slots(states):
    text=''.join(str(goal)+' '+' '.join(str(float(q)) for q in (when,*p))+'\n' for goal,when,p in states)
    return subprocess.check_output([path],input=text,text=True).split()

assert construct(D1,still,s,T-tau) and construct(D1,advance,s,T-tau)
final=construct(D,advance,s,T-tau);assert final
assert slots([(0,tau,advance),(3,T,final)])==['accepted','accepted']
assert construct(D,still,s,T-tau) is None
assert slots([(0,tau,still),(3,T,final),(1,T,construct(D1,still,s,T-tau))])==['accepted','refused','accepted']
print('Native Box2D: both prefixes preserve the old link; only early positioning admits the late joint deadline')
