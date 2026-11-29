from itertools import product,combinations
from collections import defaultdict
H=(0,1,2)
C=tuple(combinations(H,2))
def legal(code,k=1):
    n=len(code[0])
    for ab in C:
        i,j=ab
        for miss in range(n):
            if all(code[i][w]==code[j][w] for w in range(n) if w!=miss):return False
    return True
LOCAL=((1,0,0),(0,1,0),(0,0,1))
PARITY=((0,0,0),(0,1,1),(1,0,1))
CONSTANT=((1,0,0),(0,1,0),(0,0,0))
def choose(context,seen,code):
    x=[i for i in context if all(code[i][k]==v for k,v in seen.items())]
    return x[0] if len(x)==1 else None
def test():
    n=0;hits=[]
    for l in (1,2,3):
        a=list(product((0,1),repeat=l));k=0
        for tab in product(a,repeat=3):
            k+=int(legal(tab))
            n+=1
        hits.append(k)
    assert n==584 and hits==[0,0,48]
    assert legal(LOCAL) and legal(PARITY) and not legal(CONSTANT)
    assert choose((0,2),{1:0,2:0},CONSTANT) is None
    print("584 fixed binary codebooks: viable counts",hits)
if __name__=="__main__":test()
