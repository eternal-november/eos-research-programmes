"""Audit one hash-pinned NASA model-generation method using SciPy MILP.

The audited subset does not import or initialize the rest of the upstream
package. This module supplies linear expression objects, not a full PuLP
compatibility layer or a run of its official solver.
"""
import ast
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha1
from itertools import product
from pathlib import Path
from types import SimpleNamespace
import warnings
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix

PIN="0d8cb66df991db3134339779c0d8c6440cbc127d"

class Row:
    def __init__(self,e,lo,hi):self.e,self.lo,self.hi=e,lo,hi
    def __iter__(self):return iter((self.e,self.lo,self.hi))
    def __sub__(self,e):return Row(self.e-e,self.lo,self.hi)

class Expr:
    __array_priority__=1000
    def __init__(self,v=None,c=0):self.v=dict(v or {});self.c=float(c)
    @staticmethod
    def cast(o):
        if isinstance(o,Expr):return o
        return Expr(c=o)
    def __add__(self,other):
        o=self.cast(other);v=defaultdict(float,self.v)
        for k,x in o.v.items():v[k]+=x
        return Expr(v,self.c+o.c)
    __radd__=__add__
    def __mul__(self,x):return Expr({k:v*float(x) for k,v in self.v.items()},self.c*float(x))
    __rmul__=__mul__
    def __neg__(self):return self*-1
    def __sub__(self,o):return self+-self.cast(o)
    def __rsub__(self,o):return self.cast(o)+-self
    def __le__(self,o):return Row(self-o, -np.inf, 0.0)
    def __ge__(self,o):return Row(self-o, 0.0, np.inf)

class Engine:
    def __init__(self):self.ordered=[]
    def vars(self,prefix,axes,lb,ub,kind):
        assert (lb,ub,kind)==(0,1,"binary")
        def build(*parts):
            if len(parts)<len(axes):return {x:build(*parts,x) for x in axes[len(parts)]}
            e=Expr({len(self.ordered):1});e.upBound=ub;e.name=(prefix,parts)
            self.ordered.append(e)
            return e
        return build()
    def Problem(self,name,direction):
        assert direction=="min"
        self.constraints=[];self._objective=None
        return self
    def __iadd__(self,row):
        if isinstance(row,Expr):self._objective=row
        else:
            spec,label=row
            assert isinstance(label,str)
            self.constraints.append(spec)
        return self
    def run(self):
        ix=[];jx=[];vv=[];lo=[];hi=[]
        width=len(self.ordered)
        for i,(e,l,h) in enumerate(self.constraints):
            lo.append(l-e.c);hi.append(h-e.c)
            for j,v in e.v.items():
                if v:ix.append(i);jx.append(j);vv.append(v)
        A=coo_matrix((vv,(ix,jx)),shape=(len(lo),width)).tocsr()
        c=np.asarray([self._objective.v.get(k,0.) for k in range(width)])
        ub=np.asarray([v.upBound for v in self.ordered])
        sol=milp(c,integrality=np.ones(width),bounds=Bounds(np.zeros(width),ub),
                 constraints=LinearConstraint(A,lo,hi),options={"presolve":True})
        if sol.status==2:return None
        assert sol.success
        mask=np.rint(sol.x).astype(int)
        assert np.max(np.abs(sol.x-mask))<1e-7 and (0<=mask).all() and (mask<=ub).all()
        # Inputs in these fixed fixture constraints, distinct from the
        # objective's preference weights, have integer coefficients.
        assert all(float(x).is_integer() for x in vv)
        assert all(float(a).is_integer() or not np.isfinite(a) for a in (*lo,*hi))
        val=A@mask
        assert ((val>=lo)&(val<=hi)).all()
        return {e.name for e,y in zip(self.ordered,mask) if y}

def from_source(src):
    b=Path(src).read_bytes()
    assert sha1(f"blob {len(b)}\0".encode()+b).hexdigest()==PIN
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", SyntaxWarning)
        root=ast.parse(b)
    node,=(n for n in root.body if isinstance(n,ast.ClassDef) and n.name=="MOSAICPULPScheduler")
    method,=(f for f in node.body if isinstance(f,ast.FunctionDef) and f.name=="setUp")
    code=compile(ast.Module([method],[]),"official-setup-extract","exec")
    return code

def flat(xs):
    for x in xs:
        if isinstance(x,(list,tuple)):yield from flat(x)
        else:yield x

def comparison(code,contacts,where,windows):
    # The last contact index is followed by an internal application
    # index. Physical application remains separately checked.
    edges=tuple((u,v,t) for u,v,t in contacts)
    ticks=sorted({t for u,v,t in edges})
    n=len(ticks)+3
    agents=('J','P','C','A')
    tasks=("receipt","grant","decision")
    bp={k:{u:{v:0 for v in agents} for u in agents} for k in range(n)}
    for u,v,t in edges:bp[ticks.index(t)][u][v]=1
    B=SimpleNamespace(
        ComputationTime={m:{a:1 if m=="decision" and a==where else n+1 for a in agents} for m in tasks},
        ComputationLoad={m:{a:1 for a in agents} for m in tasks},
        EnergyCost={m:{a:0 for a in agents} for m in tasks},
        InitialInformation={m:{a:int((m,a) in (("receipt","J"),("grant","C"))) for a in agents} for m in tasks})
    T=SimpleNamespace(OptionalTasks={m:m!="decision" for m in tasks},TaskReward={m:0 for m in tasks},
                      IncompatibleTasks=[],DependencyList={"decision":[["grant"],["receipt"]]},
                      ProductsSize={m:1 for m in tasks})
    M=SimpleNamespace(Thor=n,AgentCapabilities=B,Tasks=T,CommWindowsBandwidth=bp,
       CommEnergyCost={k:{a:{b:0 for b in agents} for a in agents} for k in range(n)},
       _verbprint=lambda _:None,Options={"Packet Comms":True,
         "CostFunction":{"energy":0,"total_task_reward":1,"total_time":0}})
    E=Engine()
    E._vars=SimpleNamespace(dicts=E.vars)
    lib=SimpleNamespace(LpProblem=E.Problem,LpVariable=E._vars,LpBinary="binary",LpMinimize="min",
                        lpSum=lambda xs:sum(flat(xs),Expr()))
    ns={"pulp":lib,"np":np,"time":SimpleNamespace(clock=lambda:0)}
    exec(code,ns);ns["setUp"](M)
    if windows:
        for name,nxt,now in edges:
            # This source-budget adapter is intentionally separate from
            # every original linear constraint. Apply it to absolute time.
            relevant=[(x,y,t) for x,y,t in edges if y==nxt and Q(0)<=now-t<=1]
            row=sum((M.C[x][y][m][ticks.index(t)] for x,y,t in relevant
                     for m in tasks),Expr())<=1
            E+=(row,"pinned rolling receive resource")
    pick=E.run()
    return None if pick is None else {key for kind,key in pick if kind=="C"}

def finite(contacts,where,windows):
    # Exact enumeration of known-window unit-communication actions.
    # Requires a meaningful already available product, permits waiting.
    E={}
    for u,v,t in contacts:E.setdefault(t,[]).append((u,v))
    def visit(ts,info,charged):
        if not ts:return {'receipt','grant'}<=info.get(where,set())
        now=ts[0]
        actions=[None,"receipt","grant"]
        for opts in product(actions,repeat=len(E[now])):
            usage=set();ok=True;out={a:set(x) for a,x in info.items()};h=charged.copy()
            for (u,v),m in zip(E[now],opts):
                if m is None:continue
                if m not in info.get(u,()) or u in usage or v in usage or (
                        windows and v in charged and now-charged[v]<=1):
                    ok=False;break
                usage|={u,v};out.setdefault(v,set()).add(m);h[v]=now
            if ok and visit(ts[1:],out,h):return True
        return False
    return visit(sorted(E),{'J':{'receipt'},'C':{'grant'}},{})
