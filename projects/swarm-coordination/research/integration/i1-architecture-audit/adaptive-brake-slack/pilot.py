from itertools import combinations,product
from functools import lru_cache

def step(x,a,hit):
    p,f,g=x
    bp=bool(p) and a==1 and not hit
    bf=bool(f) and a==-1 and not hit
    return p-int(bp),f-int(bf),g+2*(f-p)+int(bp)-int(bf)

def policy(x):
    p,f,g=x
    if p==f==0:return 0
    if p!=f:return 1 if p>f else -1
    return 1 if g<=0 else -1

def direct(v,k,h,C):
    @lru_cache(None)
    def ok(t,x,left):
        if abs(x[2])>C:return False
        if t==h:return x[:2]==(0,0)
        return any(ok(t+1,step(x,a,False),left) and
                   (a==0 or left==0 or ok(t+1,step(x,a,True),left-1))
                   for a in (0,1,-1))
    return ok(0,(v,v,0),k)

def sweep():
    n=0
    for v in range(1,5):
        for k in range(4):
            h=2*v+k
            cap=2*k+2
            assert direct(v,k,h,cap)
            assert not direct(v,k,h,cap-1)
            assert not direct(v,k,h-1,100)
            for m in range(k+1):
                for lost in combinations(range(h),m):
                    x=(v,v,0)
                    for t in range(h):
                        x=step(x,policy(x),t in lost)
                        assert abs(x[2])<=cap
                    assert x[:2]==(0,0)
                    n+=1
    print(n,"causal pairing histories; exact optimum H=2v+k, cap=2k+2")
    for v,k in product(range(1,4),range(1,3)):
        H=2*(v+k)
        assert not any(sum(a==1 for a in cmd)>=v+k and sum(a==-1 for a in cmd)>=v+k
                       for cmd in product((-1,0,1),repeat=H-1))
        nplusminus=(1,-1)*(v+k)
        for ls in combinations(range(H),k):
            x=(v,v,0)
            for t,a in enumerate(nplusminus):x=step(x,a,t in ls)
            assert x[:2]==(0,0)
    print("six horizon controls: fixed schedules need 2(v+k) slots for stop alone")
if __name__=="__main__":sweep()
