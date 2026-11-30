from ambiguous_ack_probe import *
from world import ray

@cache
def optical(p,i,active):
    actual=panel(P[i]); b=actual[1]; center=((b[0]+b[1])/2,(b[2]+b[3])/2)
    if sum((x-y)**2 for x,y in zip(xy(p),center))>9:return "outside"
    first=ray(p,center,walls+((panel(P[active]),) if active is not None else ()))[1]
    return first if first is not None else "clear"

def probe(H,scancost,cut,end):
 @cache
 def go(p,t,S,budget):
    if all(done for _,_,done in S):
        d=back(A,frozenset().union(*(MASK[w] for w,_,_ in S)),B).get(p,100000)
        return ("return",p,t) if t+d<=end else None
    if t>=cut:return None
    if budget and t+scancost<cut:
        for i in (1,2):
            obs={}
            for w,c,done in S:obs.setdefault(optical(p,i,w if done else None),[]).append((w,c,done))
            if len(obs)==1:continue
            moves={k:go(p,t+scancost,tuple(v),budget-1) for k,v in obs.items()}
            if all(moves.values()):return ("scan",p,t,i,moves)
    if p in GEOM:
        T=tuple((w,c,done or p not in LOSSES[c]) for w,c,done in S)
        if T!=S:
            z=go(p,t+1,T,budget)
            if z:return ("send",p,t,z)
    for q in (*base[p],p):
        if q!=B and all(not done or edge(p,q) not in MASK[w] for w,c,done in S):
            z=go(q,t+1,S,budget)
            if z:return ("move",q,t,z)
    return None
 return go(A,0,tuple((w,c,False) for w,c in H),1)

if __name__=='__main__':
 h=((1,2),(2,3))
 for cost in range(2):
    d=next(d for d in range(12,22) if probe(h,cost,d,43))
    e=next(e for e in range(18,43) if probe(h,cost,d,e))
    assert (d,e)==((13,20) if cost==0 else (14,21))
    assert not probe(h,cost,d-1,43) and not probe(h,cost,22,e-1)
    print(cost,d,e)
