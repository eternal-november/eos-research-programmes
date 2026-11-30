"""Matching without storing the current work state; least-capacity leaf is exact."""
from itertools import product
from game import G,GATES,SITES,State,step
from install import direct,D,H,WORST

def fit(c,r0,r1,H):
    J=[(0,4,2),(5,8,1),(r0,D[0],2),(r1,D[1],2)]
    if any(r>=d for r,d,_ in J):return False
    return not any(sum(n for a,b,n in J if i<=a and b<=j)>sum(c[i:j])
                   for i in range(H) for j in range(i+1,H+1))

def independent(w,q,boost):
    # Effect min calendar is in support, all other context effects unchanged.
    # Fix the witnessing path across worlds; EDF uses observed quanta only.
    c=[0 if i in ((4,5,19) if w else (5,6,19)) else 1+(i==boost) for i in range(H)]
    live={(43,0,-1,-1)}
    for t in range(q,H+1):
        if any(p==0 and min(a,b)>=0 and fit(c,a,b,H) for p,k,a,b in live):return True
        if t==H:return False
        nex=set()
        for p,m,a,b in live:
            if (a<0 and t>=D[0]-1) or (b<0 and t>=D[1]-1):continue
            nex.add((p,m,a,b))
            nex.update((v,m,a,b) for v in G[p] if tuple(sorted((p,v)))!=GATES[w])
            if p in SITES:
                k=SITES.index(p)
                nex.add((p,m|(1<<k),a,b))
            if p==39:
                if m&1 and a==-1:nex.add((p,m,t,b))
                if m&2 and b==-1:nex.add((p,m,a,t))
        live=nex
    return False

def main():
    for w,q,slot in product(range(2),range(2),range(-1,H)):
        init=State() if not q else step(State(),w,("sense",0),*D)[0]
        assert independent(w,q,slot)==(direct(init,w,WORST,slot) is not None),(w,q,slot)
    print("96 independent motion-only reachability plus Hall interval checks match the live information-cell solver")
    print("least calendar reduction uses the same physically feasible mover path and release schedule under both capacity histories")

if __name__=="__main__":main()
