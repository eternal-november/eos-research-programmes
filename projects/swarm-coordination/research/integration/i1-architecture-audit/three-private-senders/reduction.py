from itertools import product
from random import Random

def compile_3sat(clauses,n):
    W=[];count=0
    def var(role):
        nonlocal count
        r=(role,count);count+=1
        return r
    C={(r,b):var(r) for r in range(3) for b in (0,1)}
    pinned={v:b for (_,b),v in C.items()}
    masters=[var(0) for _ in range(n)]
    def add(lits,goal):
        assert sorted(v[0] for v in lits)==[0,1,2]
        W.append((tuple(sorted(lits)),goal))
    def neq(a,b):
        spare=3-a[0]-b[0];assert a[0]!=b[0]
        add((a,b,C[spare,0]),1)
        add((a,b,C[spare,1]),0)
    def wire(a,b,inv):
        both=[r for r in range(3) if r not in (a[0],b[0])]
        if inv and a[0]!=b[0]:neq(a,b)
        elif inv:
            r,s=[var(z) for z in both];neq(a,r);neq(r,s);neq(s,b)
        else:
            r=var(both[0]);neq(a,r);neq(r,b)
    for clause in clauses:
        ys=[var(j) for j in range(3)]
        for k,t in enumerate(clause):wire(masters[abs(t)-1],ys[k],t<0)
        add(tuple(ys),1)
    return W,pinned

def sat(C,known):
    while True:
        new=[]
        for row in C:
            if any(v in known and known[v]==b for v,b in row):continue
            a=[(v,b) for v,b in row if v not in known]
            if not a:return False
            new.append(a)
        if not new:return True
        one=next((row[0] for row in new if len(row)==1),None)
        if one is None:break
        v,b=one;known={**known,v:b};C=new
    v=new[0][0][0]
    return any(sat(new,{**known,v:b}) for b in (0,1))

rng=Random(889)
for i in range(300):
    n=rng.randrange(2,6)
    c=[tuple((j+1)*(1 if rng.randrange(2) else -1) for j in [rng.randrange(n) for _ in range(3)])
       for _ in range(rng.randrange(1,11))]
    W,A=compile_3sat(c,n)
    assert all(any(v not in A or A[v]==b for v in vs) for vs,b in W)
    raw=any(all(any(z[abs(t)-1]==(t>0) for t in cl) for cl in c) for z in product((0,1),repeat=n))
    assert raw==sat([[(v,b) for v in vs] for vs,b in W],A)
print("300 original CNF versus explicit private-observation world instances")
