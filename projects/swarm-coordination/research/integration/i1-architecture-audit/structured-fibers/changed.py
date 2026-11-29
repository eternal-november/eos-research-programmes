"""A previously sound prefix needs only new-edge checks for a genuine pure scope change."""
from itertools import combinations,product

def feasible(prefix,h,r,edges):
    d=[max(0,x-a) for x,a in zip(h,prefix)]
    return all(d[i]+d[j]<=r for i,j in edges)

def recheck(prefix,h,r,old,new):
    assert feasible(prefix,h,r,old)
    return feasible(prefix,h,r,new-old)

E=list(combinations(range(4),2))
Gs=[{e for i,e in enumerate(E) if mask>>i & 1} for mask in range(64)]
count=0
for x in product(range(2),repeat=4):
    for src in Gs:
        if feasible(x,[1]*4,1,src):
            for dst in Gs:
                assert recheck(x,[1]*4,1,src,dst)==feasible(x,[1]*4,1,dst)
                count+=1
print(count,"exact old/current support replacement checks")
