from functools import lru_cache
from itertools import combinations_with_replacement, product

def windows(n):
    return [(i,j) for i in range(n) for j in range(i+1,n+1)]

def residual(C,jobs):
    return {(i,j):sum(C[i:j])-sum(w for r,d,w in jobs if i<=r and d<=j)
            for i,j in windows(len(C))}

def paired(support):
    assert support
    values=[residual(C,jobs) for C,jobs in support]
    return {I:min(v[I] for v in values) for I in values[0]}

def hull(R,n):
    H={}
    for width in range(n,0,-1):
        for i in range(n+1-width):
            j=i+width
            H[i,j]=min(R[i,j],H.get((i-1,j),R[i,j]),H.get((i,j+1),R[i,j]))
    return H

def debit(R,batch):
    return {I:v-sum(w for r,d,w in batch if I[0]<=r and d<=I[1]) for I,v in R.items()}

def edf(C,jobs):
    # Each cut sees only released jobs, enabled resource and time.
    n=len(C);j=jobs;work=[0]*len(j);results=[]
    for t in range(n):
        for i,(r,d,w) in enumerate(j):
            if r==t:work[i]=w
        if any(d<=t and a for (r,d,w),a in zip(j,work)):return False,results
        for _ in range(C[t]):
            q=[i for i,(r,d,w) in enumerate(j) if r<=t<d and work[i]]
            if q:
                k=min(q,key=lambda x:(j[x][1],x))
                work[k]-=1;results.append((t,k,work[k]))
    return not any(work),results

def exhaustive(C,js):
    end=tuple(w for r,d,w in js)
    @lru_cache(None)
    def state(t,k,left):
        if not any(left):return True
        if t==len(C) or any(d<=t and w for (r,d,_),w in zip(js,left)):return False
        if k:
            for i,(r,d,w) in enumerate(js):
                if left[i] and r<=t<d:
                    if state(t,k-1,left[:i]+(left[i]-1,)+left[i+1:]):return True
        return state(t+1,C[t+1] if t+1<len(C) else 0,left)
    return state(0,C[0],end)

def main():
    cnt=0;hchecks=0
    for n in range(1,5):
      options=[(*I,w) for I in windows(n) for w in (1,2)]
      for C in product((0,1,2),repeat=n):
        for js in [(),*((z,) for z in options),*combinations_with_replacement(options,2)]:
            R=residual(C,js)
            assert (min(R.values())>=0)==edf(C,js)[0]==exhaustive(C,js)
            cnt+=1
            if min(R.values())<0:continue
            H=hull(R,n)
            for I in windows(n):
                w=H[I]
                assert w>=0
                for b in ((I+(w,)),(I+(w+1,))):
                    batch=(b,)
                    assert hull(debit(R,batch),n)==hull(debit(H,batch),n)
                    assert (min(debit(R,batch).values())>=0)==(b[-1]==w)
                hchecks+=1
    print(f"{cnt} exact Hall interval/causal EDF/exhaustive agreement cases")
    print(f"{hchecks} exact maximal singleton and incremental quotient comparisons")
    R0=residual((2,0,0),((0,1,1),(1,3,1)))
    assert min(v for (i,j),v in R0.items() if i==0)>=0 and R0[1,3]<0
    print("prefix-only slack fails when newly released work cannot use early capacity")
    before=((0,3,1),)
    after=((1,3,1),)
    left=(1,0,0);right=(0,1,0)
    assert hull(residual(left,before),3)==hull(residual(right,before),3)
    assert edf(left,after)[0] is False and edf(right,after)[0] is True
    print("a changed existing release is not an additive amendment; the old hull cannot decide it")
if __name__=="__main__":main()
