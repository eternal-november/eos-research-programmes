from itertools import combinations,product
from random import Random

EDGES=((0,1),(1,2),(0,2))

def min_splits(n,edges):
    vals=[]
    for colors in product((0,1),repeat=n):
        cuts=tuple(e for e in edges if colors[e[0]]==colors[e[1]])
        vals.append((len(cuts),colors,cuts))
    return min(vals)

def verify(n,E,colors,split):
    # Each split is local to one specified incidence and that edge.
    # No free disclosure in other contexts.
    return all(colors[x]!=colors[y] or (x,y) in split for x,y in E)

def independent(n,E,K):
    for sub in combinations(E,K):
        for x in product((0,1),repeat=n):
            if verify(n,E,x,sub):return True
    return False

def main():
    rng=Random(20155)
    for _ in range(350):
        n=rng.randrange(2,7)
        E=tuple(e for e in combinations(range(n),2) if rng.randrange(4)==0)
        m,c,cut=min_splits(n,E)
        assert verify(n,E,c,cut)
        assert independent(n,E,m) and (m==0 or not independent(n,E,m-1))
        assert len(E)-m==max(sum(x[i]!=x[j] for i,j in E) for x in product(range(2),repeat=n))
    m,c,cut=min_splits(3,EDGES)
    assert m==1
    assert verify(3,EDGES,(0,1,0),{(0,2)})
    # Three-role Max-Cut construction: path endpoints share
    # role 0; internal vertices are roles 1 and 2.
    for a,b in product((0,1),repeat=2):
        opt=max(sum(x!=y for x,y in zip((a,l,r),(l,r,b))) for l,r in product((0,1),repeat=2))
        assert opt==2+int(a!=b)
    print("350 exact scoped-incidence split checks; odd triangle requires one local split")
if __name__=="__main__":main()
