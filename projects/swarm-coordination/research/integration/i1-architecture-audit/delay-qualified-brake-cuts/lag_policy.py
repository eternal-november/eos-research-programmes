"""One-cut-behind outcome policy uses speed order alone."""
from itertools import combinations,product
from belief import search
from adaptive_pilot import step,policy

def symbol(delayed):
    p,f=delayed
    return 1 if p>f else -1 if p<f else 2 if p else 0

def action(code,last):
    return -last if code==2 else code

def choose(delayed,last):
    return action(symbol(delayed),last)

def lag_run(v,k,loss):
    x=(v,v,0)
    old=x[:2]
    prev=-1
    peak=0
    for t in range(2*v+k):
        a=choose(old,prev)
        p,f,g=x
        assert abs(p-f)<=1
        if p!=f:assert a==(1 if p>f else -1)
        if p or f:assert (p>0 and a==1) or (f>0 and a==-1)
        y=step(x,a,t in loss)
        assert abs(y[0]-y[1])<=1 and abs(y[2])<=2*k+2
        old,prev,x=x[:2],a,y
        peak=max(peak,abs(x[2]))
    assert x[:2]==(0,0)
    return peak

def main():
    count=0
    for v,k in product(range(1,8),range(7)):
        H=2*v+k
        worst=0
        for m in range(k+1):
            for loss in combinations(range(H),m):
                worst=max(worst,lag_run(v,k,loss))
                count+=1
        assert worst==2*k+2
    for v,k in product(range(1,5),range(5)):
        assert search(v,k,2*v+k,1,2*k+2)
        assert not search(v,k,2*v+k,1,2*k+1)
    x=old=(3,3,0);a=0;maxg=0
    for t in range(8):
        guess=step(old,a,False)
        a=policy(guess) or policy(old)
        old,x=x,step(x,a,t in (0,4))
        maxg=max(maxg,abs(x[2]))
    assert maxg==8 and x[:2]==(0,0)
    assert search(3,2,8,1,6)
    print(f"one-cut sign-only rule: {count} exact histories; 20 same-information optimum checks")
if __name__=="__main__":main()
