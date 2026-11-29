from itertools import product
from random import Random
from scipy.optimize import linprog

rng=Random(4910)
count=0
for k in range(2,7):
    for _ in range(80):
        split=rng.randrange(1,k);h=rng.randrange(1,4);r=rng.randrange(2*h+1)
        E=[(i,j) for i in range(split) for j in range(split,k) if rng.randrange(2)]
        direct=max(sum(d) for d in product(range(h+1),repeat=k)
                   if all(d[i]+d[j]<=r for i,j in E))
        rows=[[int(v in (i,j)) for v in range(k)] for i,j in E] or None
        sol=linprog([-1]*k,A_ub=rows,b_ub=[r]*len(E) if E else None,
                    bounds=[(0,h)]*k,method="highs")
        assert sol.success and abs(sol.fun+direct)<1e-7
        count+=1
tri=linprog([-1]*3,A_ub=[[1,1,0],[0,1,1],[1,0,1]],b_ub=[1]*3,
            bounds=[(0,1)]*3,method="highs")
assert abs(tri.fun+1.5)<1e-8
print(count,"bipartite optimum tests; an odd triangle breaks the LP test at unit deficit")
