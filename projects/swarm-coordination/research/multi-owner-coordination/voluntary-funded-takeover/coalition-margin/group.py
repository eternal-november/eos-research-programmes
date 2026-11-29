from itertools import product
C=(0,2)
V=(1,3)
E=(1,1,0,1)
Z=(0,0)
BASE0=((1,0),(1,2),Z,(3,2))
BASE1=((0,1),(0,3),Z,(2,3))
RIGID=((1,2),(1,2),Z,(1,2))
PARTIAL=((0,1),(0,1),Z,Z)
XS=(1,1,0,0)

def value(t,r,X,M):
    p,q=M[r];x=X[r]
    return (q-C[t//2]*x,V[t%2]*x-p)

def individual(X,M):
    return all(value(a,a,X,M)[side]>=value(a,a^(2 if side==0 else 1),X,M)[side]
               for a,side in product(range(4),range(2)))

def joint(X,M):
    if not individual(X,M):return False
    for a,b in product(range(4),repeat=2):
        before=value(a,a,X,M)
        after=value(a,b,X,M)
        if before!=after and all(x>=y for x,y in zip(after,before)):return False
    return True

def solve(X,margin,R):
    choices=[]
    for i,x in enumerate(X):
        if not x:choices.append([Z]);continue
        choices.append([(p,q) for p in range(V[i%2]-margin+1)
                        for q in range(C[i//2]+margin,p+R+1)])
    return [M for M in product(*choices) if joint(X,M)]

def main():
    assert individual(E,BASE0) and individual(E,BASE1)
    assert not joint(E,BASE0) and not joint(E,BASE1)
    assert value(0,0,E,BASE0)==(0,0) and value(0,1,E,BASE0)==(2,0)
    assert value(2,2,E,BASE1)==(0,0) and value(2,1,E,BASE1)==(1,1)
    assert joint(E,RIGID) and value(2,1,E,RIGID)==(0,0)
    assert not solve(E,0,0)
    for R in range(1,9):
        assert solve(E,0,R)==[RIGID]
    for R in range(9):assert not solve(E,1,R)
    assert joint(XS,PARTIAL) and solve(XS,1,1)
    for X in product((0,1),repeat=4):
        if X[2]:continue # keep no costly negative-welfare trade
        if sum(X)>=2:assert not solve(X,1,0)
    print("exact finite price tables: unique full-service joint-proof zero-margin table; no positive-margin equivalent")
if __name__=="__main__":main()
