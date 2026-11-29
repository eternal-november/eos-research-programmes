from itertools import product

def floor_guarantee(n,k,m,c=0):
    assert k>=2 and 0<=m<=n and 0<=c<=n-m
    return m+(n-m-c)//k

def need_late(n,k,target):
    assert k>=2 and 0<=target<=n
    return max(0,(k*target-n+k-2)//(k-1))

def plan_prefix(n,k,m,c,seen=None):
    if seen is None:return tuple(i%k for i in range(n-m-c))
    return (seen,)*(n-m-c)

def actual(b,plan,m):
    return m+plan.count(b)

def main():
    cases=0
    for k in range(2,5):
        for n in range(0,9):
            for m in range(n+1):
                for c in range(n-m+1):
                    r=n-m-c
                    best=max(min(actual(b,p,m) for b in range(k))
                             for p in product(range(k),repeat=r))
                    blind=plan_prefix(n,k,m,c)
                    assert min(actual(b,blind,m) for b in range(k))==best==floor_guarantee(n,k,m,c)
                    for b in range(k):
                        assert actual(b,plan_prefix(n,k,m,c,b),m)==n-c
                    cases+=1
            for target in range(n+1):
                assert need_late(n,k,target)==next(m for m in range(n+1)
                       if floor_guarantee(n,k,m)>=target)
    assert floor_guarantee(7,2,1)==4
    assert floor_guarantee(7,2,1,2)==3
    assert need_late(7,2,5)==3
    print(cases,'exact direct comparisons; minimal late reserve checked for each target')
    print('seven bytes: one late token gives four blind; two byte query gives five timely or three erased')
if __name__=='__main__':main()
