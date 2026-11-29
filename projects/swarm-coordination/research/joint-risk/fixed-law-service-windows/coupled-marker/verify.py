from itertools import product,combinations
from fractions import Fraction as F

def exact(q,k):
    n=len(q)
    bad=[sum(q[i] for i in s) for s in combinations(range(n),k)]
    total=sum(q)
    return F(1,4)+max(bad)/(4*n), (3*total-max(bad))/(4*n), F(1,4)+total/(4*n)

rows=0
for n in range(1,8):
    for k in range(1,n+1):
        for alpha in (F(0),F(1,4),F(1,2),F(1)):
            cap=F(1,4)+k*alpha/(4*n)
            score=(3*n-k)*alpha/(4*n)
            risk,gain,rect=exact((alpha,)*n,k)
            assert risk==cap and gain==score
            risk,gain,rect=exact((k*alpha/n,)*n,k)
            assert rect==cap and gain==k*score/n
            for q in product((F(0),F(1,2),F(1)),repeat=n):
                risk,gain,rect=exact(q,k)
                if risk<=cap: assert gain<=score
                if rect<=cap: assert gain<=k*score/n
                rows+=1
print('checked policy/law-menu combinations',rows)
