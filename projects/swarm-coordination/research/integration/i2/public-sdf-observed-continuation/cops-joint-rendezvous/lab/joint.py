"""COPS joint two-actor movement and movement-carried report flow."""
from functools import lru_cache
from itertools import product
from pathlib import Path
import numpy as np
import scipy.sparse as sp
from bridge import FixtureGraph,initialize
from source import *
from routing import contacts

COPS,Constraint=initialize(Path(__file__).with_name("up"))
CUT=2
R2=Q(25,4)
A,B=INSPECTION,SENTINEL
KEYS={p:f"{p[0]}{p[1]}" for p in nodes}
AT={v:k for k,v in KEYS.items()}
STEP=((0,0),(-1,0),(1,0),(0,-1),(0,1))

@lru_cache(None)
def conflict(a,x,b,y):
    return x==y or (a,b)==(y,x) or a==b

def shape():
    for p,q in product(range(-2,3),repeat=2):
        for x,v in product(STEP,repeat=2):
            b=(p,q);y=(p+v[0],q+v[1])
            assert conflict((0,0),x,b,y)==(closest2((0,0),x,b,y)<=(2*R)**2)

@lru_cache(None)
def graph(i,h):
    stop=PANELS[i]
    G={v:tuple(q for q in near(v) if edge(v,q)!=stop) for v in nodes}
    left=distances(A,{stop});right=distances(B,{stop})
    ah=distances(A_HOME,{stop});bh=distances(CUT2,{stop})
    sets={
        "A":tuple(frozenset(x for x in nodes if left[x]<=t and ah[x]<=h-t) for t in range(h+1)),
        "B":tuple(frozenset(x for x in nodes if right[x]<=t and bh[x]<=h-t
                           and (x!=CUT2 or t==h)) for t in range(h+1))
    }
    ls=contacts(i)
    links=frozenset((x,y) for x in ls for y,e in ls[x].items() if e<=R2)
    return G,links,sets

@lru_cache(None)
def direct(i,h):
    G,links,S=graph(i,h)
    if A not in S["A"][0] or B not in S["B"][0]:return None
    layers={(A,B):()}
    for t in range(1,h+1):
        p={}
        for (a,b),word in layers.items():
            for x,y in product(G[a],G[b]):
                if (x not in S["A"][t] or y not in S["B"][t] or conflict(a,x,b,y)
                    or (t==CUT and (x,y) not in links)): continue
                p.setdefault((x,y),word+((x,y),))
        layers=p
    return layers.get((A_HOME,CUT2))

@lru_cache(None)
def published(i,h):
    G,L,S=graph(i,h)
    if h<CUT or A not in S["A"][0] or B not in S["B"][0]:return None
    used=set().union(*S["A"],*S["B"])
    moves=tuple((KEYS[x],KEYS[y]) for x in used for y in G[x] if y in used)
    links=tuple(sorted((KEYS[x],KEYS[y]) for x,y in L if x in used and y in used))
    class Scoped(COPS):
        def _solve(self,obj,cons,**kwargs):
            E=[];I=[]
            for role in ("A","B"):
                for t in range(h+1):
                    E.append(([self.get_z_idx(role,KEYS[v],t) for v in sorted(S[role][t])],1))
            for t in range(h+1):
                if t!=CUT:
                    E.extend(([self.get_fbar_idx(0,x,y,t)],0) for x,y in links)
            for t in range(h):
                for a,b in product(S["A"][t],S["B"][t]):
                    for x,y in product(G[a],G[b]):
                        if x in S["A"][t+1] and y in S["B"][t+1] and conflict(a,x,b,y):
                            I.append(([self.get_xf_idx("A",KEYS[a],KEYS[x],t),
                                       self.get_xf_idx("B",KEYS[b],KEYS[y],t)],1))
            def mat(rows):
                ix=[];j=[];rhs=[]
                for inds,b in rows:
                    ix.extend([len(rhs)]*len(inds));j.extend(inds);rhs.append(b)
                return sp.coo_matrix((np.ones(len(j)),(ix,j)),shape=(len(rhs),len(obj))),np.array(rhs)
            eq,b=mat(E);iq,d=mat(I)
            return super()._solve(obj,cons & Constraint(A_eq=eq,b_eq=b,A_iq=iq,b_iq=d),**kwargs)
    g=FixtureGraph(moves,links,{"A":KEYS[A],"B":KEYS[B]})
    c=Scoped(graph=g,master=["A"],static_agents=[],src=["A"],snk=["B"],always_src=True)
    c.T=h
    z=c.solve_flow(master=False,connectivity=True,frontier_reward=False,cut=False)
    if z["status"]=="infeasible":return None
    assert z["status"]=="optimal"
    out=tuple((AT[c.traj["A",t]],AT[c.traj["B",t]]) for t in range(1,h+1))
    a,b=out[CUT-1];slot=c.get_fbar_idx(0,KEYS[a],KEYS[b],CUT)
    assert z["x"][slot]>=1
    return out

def consistency(i,w):
    assert w[-1]==(A_HOME,CUT2)
    assert (w[CUT-1]) in graph(i,len(w))[1]
    states=((A,B),)+tuple(w)
    assert all(drive_ok(a,x,b,y,{PANELS[i]}) for (a,b),(x,y) in zip(states,states[1:]))
    assert all(b!=CUT2 for a,b in w[:-1])

def main():
    shape()
    for i in (0,1):
        opts=(4,8)[i]
        for h in range(2,opts+2):
            a,b=published(i,h),direct(i,h)
            want=h>=opts
            assert (a is not None)==(b is not None)==want,(i,h,a,b)
            if want:
                consistency(i,a);consistency(i,b)
            print(i,h,'both accept' if want else 'both infeasible')
if __name__=="__main__":main()
