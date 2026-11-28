from collections import Counter
from fractions import Fraction as Q
from itertools import product, combinations
from pathlib import Path
import json
import lease_replay as lease
import physical_replay as phys
import risk_replay as gate
from core import SourceRow,qualified

def lease_checks():
    n=0
    for v in (1,2,3):
      for w in lease.words(v):
        path=lease.physical(v,w)
        for old,export,late,scope in product(range(2),range(2),range(2),range(4)):
          law=lease.Law(old,export,late,scope)
          for order in ("early","late"):
            bound=lease.direct(path,law,order)
            for cap in (0,4,8,12,20):
              rows=[]
              for i,h in enumerate(path):
                m={}
                for a in lease.A:
                  p=lease.edge(h,a)
                  m[str(a)]=(a in lease.SCOPE[scope],p is None or p>cap)
                rows.append(SourceRow(str(i),lease.ledger(h,law,order),False,m))
              ans=qualified(rows,"zero")
              assert ans is not None # idle is always a lawful option
              assert (ans[1]==0)==(bound is not None and bound<=cap)
              n+=1
    return n

def gate_checks():
    n=0
    for l in Path("risk_PORTAL.jsonl").read_text().splitlines():
      p=json.loads(l)
      for N in (4,6,8):
        event=gate.requests(p,N)
        W=set(range(N))
        for aw in combinations(range(N),N//2):
          A=set().union(*(event(i,j) for j,i in enumerate(aw)))
          x,y,*_=sorted(W-A)
          options=[event(x,N),event(y,N)]
          for B in ({x,*sorted(W-{x,y})[:N//2-1]}, {x,y,*sorted(W-{x,y})[:N//2-2]}):
            cells=(B,W-B)
            for D in (event(min(A),N+1),event(x,N+1)):
              r=[SourceRow(str(i),int(i in B),i in A|D,
                           {str(k):(True,i in J) for k,J in enumerate(options)}) for i in W]
              ans=qualified(r,"leave-one-out")
              assert ans is not None and ans[1]==gate.direct(N,A,D,cells,(options,options))
              n+=1
    return n

def physical_checks():
    ans=[]
    tr=list(phys.rows(2,(1,1,-1,-1)))
    for d in (Q(1,4),Q(1,2),Q(3,4)):
        tab=phys.cuts(tr,d)
        D,F,_=phys.parts(tab,11)
        A={e for e,_,s in tr if s[1]>9}
        for masked in (False,True):
            model=[]
            for e,(p,f,g),_ in tr:
                u=(p,f,g+2*d*(f-p))
                opts={}
                for a in (-1,0,1):
                    z=phys.step(u,a,False,True)
                    safe=(a!=1 or not masked or e!=0)
                    opts[str(a)]=(safe,z[:2]!=(0,0) or max(abs(u[2]),abs(z[2]))>11)
                model.append(SourceRow(str(e),int(p>0),e in A|D,opts))
            z=qualified(model,"leave-one-out")
            if not masked:assert z[1]==phys.risk(len(tr),A|D|F)
            if masked:assert z[1]>phys.risk(len(tr),A)
            ans.append((str(d),masked,str(z[1])))
    # Even an already exposed world cannot amortize a forbidden act.
    x=[SourceRow("old","same",True,{"go":(False,False)})]
    assert qualified(x,"zero") is None
    return ans

if __name__=="__main__":
    print("qualified leased formation",lease_checks())
    print("qualified causal gate policy",gate_checks())
    print("attained mixed-risk formation",physical_checks())
