"""An exact edge addition to a synchronized signed source graph."""
from collections import defaultdict, deque
from itertools import product
from random import Random

class Index:
    def __init__(self,n,E):
        self.n=n;self.E=set()
        self.out=defaultdict(lambda: defaultdict(set))
        self.by=defaultdict(set)
        self.add(E)
    def add(self,es):
        for u,l,s,v in es:
            self.E.add((u,l,s,v));self.out[u][l].add((s,v));self.by[l].add((u,s,v))
    def neighbors(self,state):
        x,y,p=state
        X,Y=self.out[x],self.out[y]
        for l in (X.keys()&Y.keys())-{''}:
            for (r,v),(s,w) in product(X[l],Y[l]):yield v,w,p^r^s
        for s,v in X.get('',()):yield v,y,p^s
        for s,w in Y.get('',()):yield x,w,p^s
    def flood(self,S,seeds):
        todo=deque()
        for x in seeds:
            if x not in S:S.add(x);todo.append(x)
        changed=len(todo)
        inspections=0
        while todo:
            v=todo.popleft()
            for w in self.neighbors(v):
                inspections+=1
                if w not in S:S.add(w);todo.append(w);changed+=1
        return changed,inspections
    def full(self):
        S=set();self.flood(S,[(0,0,0)]);return S
    def update(self,R,E):
        es=set(E)-self.E;self.add(es);seeds=set();pairs=0
        for u,l,s,v in es:
            # After adding the whole batch, pair each changed visible
            # edge with any edge of that label, including another edit.
            if l:
                for x,t,w in self.by[l]:
                    pairs+=1
                    for p in range(2):
                        if (u,x,p) in R:seeds.add((v,w,p^s^t))
                        if (x,u,p) in R:seeds.add((w,v,p^s^t))
            else:
                for x,p in product(range(self.n),range(2)):
                    pairs+=1
                    if (u,x,p) in R:seeds.add((v,x,p^s))
                    if (x,u,p) in R:seeds.add((x,v,p^s))
        reached,inspected=self.flood(R,seeds)
        return pairs,reached,inspected

def full(E):
    # Simple all-pairs round closure independent of the incremental index.
    R={(0,0,0)}
    E=set(E)
    while True:
        J=set(R)
        for x,y,p in R:
            for u,l,s,v in E:
                if u!=x:continue
                if not l:J.add((v,y,p^s))
                else:
                    J.update((v,w,p^s^t) for a,k,t,w in E if a==y and l==k)
            J.update((x,w,p^s) for a,k,s,w in E if a==y and not k)
        if J==R:return J
        R=J

def bad(R,cut):return any(p==1 and x in cut and y in cut for x,y,p in R)
base={(0,'E',0,1),(1,'F',0,4)}
A={(0,'E',1,2)}
B={(2,'F',0,4)}
cut={4}
assert not bad(full(base),cut)
assert not bad(full(base|A),cut) and not bad(full(base|B),cut)
assert bad(full(base|A|B),cut)

def main():
    rng=Random(404)
    for n in range(2,7):
        U=list(product(range(n),('','E','F'),range(2),range(n)))
        for i in range(200):
            E=set(rng.sample(U,n+2));ix=Index(n,E);R=ix.full()
            assert R==full(E)
            for j in range(4):
                D=set(rng.sample(U,4));ix.update(R,D);E|=D
                assert R==full(E)
    ix=Index(5,base);R=ix.full();ix.update(R,A);assert not bad(R,cut)
    ix.update(R,B);assert bad(R,cut) and R==full(base|A|B)
    print('4,000 signed twin frontiers match full recomputation after edit batches')
    print('Two individually harmless edit alternatives create an incompatible completed cut together')
if __name__=='__main__':main()
