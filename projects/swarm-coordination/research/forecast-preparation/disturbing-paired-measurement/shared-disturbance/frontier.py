"""Exact scalar intersection including a shared disturbance budget."""
from bridge import interval
from fractions import Fraction as F

def tv(p,q):
    return sum(abs(x-y) for x,y in zip(p,q))/2

def cells(a,b,h):
    return (1-a-b+h,b-h,a-h,h)

def sharpen(a,b,c,d,e,ux,uy,union):
    a,b,c,d,e,ux,uy,union=map(F,(a,b,c,d,e,ux,uy,union))
    r=interval(a,b,c,d,e,ux,uy)
    if r is None:
        return None
    # For any sum-zero cell differences, TV is max over all subset
    # sums. Exact affine endpoint elimination: intersect
    # affine inequalities, with no need to enumerate coupling tables.
    base=[x-y for x,y in zip(cells(a,b,0),cells(c,d,e))]
    slope=(1,-1,-1,1)
    low,high=r
    for mask in range(16):
        ns=[i for i in range(4) if mask>>i & 1]
        p=sum(base[i] for i in ns); q=sum(slope[i] for i in ns)
        if q>0:high=min(high,(union-p)/q)
        elif q<0:low=max(low,(union-p)/q)
        elif p>union:return None
    return (low,high) if low<=high else None

if __name__=="__main__":
    a=F(1,4); b=F(1,8)
    assert sharpen(a,a,a,a,b,b,b,b)==(F(1,16),F(3,16))
    print('axis-only deployment risk 1/4..1/2; shared 1/8 gives 5/16..7/16')
