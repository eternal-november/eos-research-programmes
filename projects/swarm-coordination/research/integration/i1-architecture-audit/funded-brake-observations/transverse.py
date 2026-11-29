"""Exact independent fixed-path CSP; never calls the belief-policy recursion."""
from itertools import product,combinations
from plan import minimum,CASES

def paths(erasures,U,cap):
    out=[]
    for moves in product((-1,0,1),repeat=5):
        p=f=2;gap=0;peak=0
        states=[(p,f)]
        for t,cmd in enumerate(moves):
            pb=int(t!=erasures and cmd==1 and p>0)
            fb=int(t!=erasures and cmd==-1 and f>0)
            gap+=2*(f-p)+pb-fb
            p-=pb;f-=fb
            states.append((p,f));peak=max(peak,abs(gap))
        if not p and not f and peak<=cap:
            obs=tuple(tuple(states[s-1] for s in U if s<=t) for t in range(5))
            out.append((moves,obs))
    return out

def compatible(a,b):
    p,P=a;r,R=b
    for i in range(5):
        if P[i]!=R[i]:return True
        if p[i]!=r[i]:return False
    return True

def direct(U,cap):
    def try_one(domains):
        if not domains:return True
        first,*rest=sorted(domains,key=len)
        return any(try_one([[b for b in B if compatible(a,b)] for B in rest]) for a in first)
    return try_one([paths(e,U,cap) for e in CASES])

def main():
    for m in range(4):
        for U in combinations((2,3,4),m):
            cap=minimum(U)
            if cap is None:assert not direct(U,24)
            else:assert direct(U,cap) and not direct(U,cap-1)
    print("all eight report-cut masks agree with independent complete path compatibility")
if __name__=="__main__":main()
