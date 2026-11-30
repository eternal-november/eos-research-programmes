"""Tree upper bound, source qualification and scoped exact correction."""
from fractions import Fraction
from itertools import combinations

def mst(n,weights):
    parent=list(range(n))
    def root(i):
        while parent[i]!=i:i=parent[i]
        return i
    chosen=[]
    for value,i,j in sorted(weights,reverse=True):
        a,b=root(i),root(j)
        if a!=b:parent[a]=b;chosen.append((i,j))
    assert len(chosen)==n-1
    return tuple(sorted(chosen))

def stats(n,cohorts):
    p=[sum((w for S,w in cohorts if i in S),Fraction()) for i in range(n)]
    edges=[(sum((w for S,w in cohorts if i in S and j in S),Fraction()),i,j)
           for i,j in combinations(range(n),2)]
    return p,edges

def count(tree,S):
    # The induced graph is a forest because the parent graph is a tree.
    return len(S)-sum(i in S and j in S for i,j in tree)

def raw(tree,p,edges):
    w={(i,j):a for a,i,j in edges}
    return sum(p)-sum(w[e] for e in tree)

def correct(tree,cohorts):
    return sum((w*max(0,count(tree,S)-1) for S,w in cohorts),Fraction())

def exact(tree,cohorts):
    return all(count(tree,S)==1 for S,w in cohorts if S and w)

def union(cohorts):
    return sum((w for S,w in cohorts if S),Fraction())

def uniform(n,admitted_supports):
    # Pure support qualification, independent of probability calibration.
    rows=sorted(set().union(*map(set,admitted_supports)),key=lambda R:tuple(sorted(R)))
    assert rows
    c=[(x,Fraction(1,len(rows))) for x in rows]
    _,e=stats(n,c);T=mst(n,e)
    return T if exact(T,c) else None

def checks():
    from itertools import product
    n=3
    S=[frozenset(i for i in range(n) if q&(1<<i)) for q in range(1<<n)]
    k=0
    for m in range(1,1<<len(S)):
        s=[S[i] for i in range(len(S)) if m&(1<<i)]
        c=[(x,Fraction(1,len(s))) for x in s]
        p,e=stats(n,c);t=mst(n,e)
        assert raw(t,p,e)-correct(t,c)==union(c)
        assert exact(t,c)==(raw(t,p,e)==union(c))
        k+=1
    left=(frozenset((0,1)),frozenset((1,2)))
    right=(frozenset((0,2)),frozenset((1,2)))
    assert uniform(3,(left,)) and uniform(3,(right,))
    assert uniform(3,(left,right)) is None
    print(k,"exact support profiles against full-cohort union")
if __name__=="__main__":checks()
