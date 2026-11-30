import contextlib, hashlib, importlib.util, io, os, sys
from itertools import product
from pathlib import Path
from fractions import Fraction as F
from scipy.optimize import linprog
import numpy as np
import localgraph

EXPECTED_BLOB='02c24195f1e4d8906ade275de2d328f503f95ad3'
# Externally fetched, unmodified author source; no copy shipped.
p=Path(sys.argv[1]);b=p.read_bytes()
assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==EXPECTED_BLOB
if os.getenv('EXACT_SMALL_GRAPH')=='1':
    sys.modules['networkx']=localgraph
else:
    import networkx as nx
    # Where upstream NetworkX is installed, verify the substitute on every graph
    # on 2-4 vertices, including disconnected and complete graphs.
    from itertools import combinations
    for n in range(2,5):
        edges=list(combinations(range(n),2))
        for bits in product((0,1),repeat=len(edges)):
            a=nx.Graph();q=localgraph.Graph()
            for g in a,q:
                g.add_nodes_from(range(n));g.add_edges_from(e for e,b in zip(edges,bits) if b)
            assert localgraph.node_connectivity(q)==nx.node_connectivity(a)
            assert localgraph.edge_connectivity(q)==nx.edge_connectivity(a)
s=importlib.util.spec_from_file_location('author',p); m=importlib.util.module_from_spec(s);s.loader.exec_module(m)

# Physical problem: retain initial connected path and ordered clearance g, old
# left endpoint remains at 0. The new requirement is K3 by T at speed V per axis.
# Optionally preserve a middle lower appointment u at the same deadline. A
# straight path is legal iff the endpoints of all these affine guards are legal.
def cut(x,g,r,u,T,V):
    _,v,w=x
    if not 2*g<=r or w-r>V*T:return None
    c=r
    lo=max(g,u,v-V*T)
    hi=min(c-g,v+V*T)
    return (F(0),min(max(v,lo),hi),c) if lo<=hi else None

def lp(x,g,r,u,T,V):
    return linprog([0,0,0],A_ub=[[1,-1,0],[0,1,-1],[1,0,-1],[0,-1,0],[-1,0,1]],
      b_ub=list(map(float,[-g,-g,r,-u,r])),bounds=[(0,0)]+[(float(t-V*T),float(t+V*T)) for t in x[1:]],method='highs')

def check(x,g,r,u,T,V,y):
    a,b,c=y
    assert a==0 and b>=u and 2*g<=c<=r
    assert g<=b-a<=r and g<=c-b<=r
    assert all(abs(a-b)<=V*T for a,b in zip(x,y))

x=(F(0),F(36,100),F(75,100)); g=F(16,100);r=F(42,100);V=F(1); T=F(33,100)
with contextlib.redirect_stdout(io.StringIO()):
    out=m.DEADR_naive_check(K=2,delta=float(r),seed=35,N=3,plots=False,locations=np.array([x,(0,0,0)],float))
y=out[0][0];assert out[3]==1 and out[6]==2 and y[0]>0.16
assert abs(y[1]-float(x[1]))<1e-12 and y[2]-y[0]<=float(r)+1e-12
# Independent derivation of the nominal source behavior when only the
# missing outer edge is pulled: endpoints preserve their midpoint and the
# diameter contracts by 0.98 on each iteration. Existing links stay in range.
steps=next(k for k in range(1000) if float(x[2])*.98**k<=float(r))
assert abs(y[0]-(float(x[2])-float(x[2])*.98**steps)/2)<1e-12
assert abs(y[2]-(float(x[2])+float(x[2])*.98**steps)/2)<1e-12
assert out[-1]==steps
for u,ok in [(F(0),True),(F(26,100),True),(F(29,100),False)]:
    z=cut(x,g,r,u,T,V)
    assert (z is not None)==ok==lp(x,g,r,u,T,V).success
    if z:check(x,g,r,u,T,V,z)
# The stronger same-information global repair ties the contextual detector.
# Enumerate only genuinely initially path-connected (not K3) safe fixtures.
n=0
for v,w,g,r,u,T in product((3,4),(6,7,8),(1,2),(4,5),(0,2,3,4),(0,1,2,3,4)):
    if not (g<=v<=r and g<=w-v<=r<w):continue
    x=tuple(F(z,10) for z in (0,v,w));g,r,u,T=map(lambda z:F(z,10),(g,r,u,T))
    z=cut(x,g,r,u,T,V)
    assert (z is not None)==lp(x,g,r,u,T,V).success
    if z:check(x,g,r,u,T,V,z)
    n+=1
print('Pinned DEA-DR-k source: path to K3 in',steps,'iterations; left position',round(float(y[0]),9),'violates old hold')
print('Exact same-information global LP ties joint envelope in',n,'scope-matched families')
print('Connected K3 repair still possible alone; the amended middle appointment removes the joint solution')

# Actual source-backed plant receives proposals, not pre-labeled scenarios.
import subprocess
plant=Path(__file__).resolve().parent/'plant'
def drive(protect,T,u,xyz):
    return subprocess.check_output([plant],input=str(int(protect))+' '+' '.join(str(float(v)) for v in (T,u,*xyz)),text=True).strip()
j=(F(0),F(26,100),F(42,100))
assert drive(0,F(33,100),F(29,100),y)=='K3'
assert drive(1,F(33,100),F(29,100),y)=='old-duty-refusal'
assert drive(1,F(33,100),F(26,100),j)=='K3'
assert drive(1,F(32,100),F(26,100),j)=='deadline-refusal'
assert drive(1,F(33,100),F(29,100),j)=='guard-refusal'
assert drive(1,F(33,100),F(29,100),(0,.36,.75))=='old-path-only'
print('Native Box2D: standalone, joint-positive, changed-duty and deadline boundary match')
