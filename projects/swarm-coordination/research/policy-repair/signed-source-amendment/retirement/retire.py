"""Update witnessed signed reachability without revoking realized prefixes."""
from collections import defaultdict,deque
from itertools import product
from random import Random

class Model:
    def __init__(self,E):
        self.E=set();self.out=defaultdict(lambda: defaultdict(set));self.pred=defaultdict(lambda: defaultdict(set));self.by=defaultdict(set)
        self.change(set(),set(E))
    def change(self,remove,add):
        assert not (remove&add) and remove<=self.E and not (add&self.E)
        for u,l,s,v in sorted(remove):
            self.E.remove((u,l,s,v));self.out[u][l].remove((s,v));self.pred[v][l].remove((u,s));self.by[l].remove((u,l,s,v))
            if not self.out[u][l]:del self.out[u][l]
            if not self.pred[v][l]:del self.pred[v][l]
        for u,l,s,v in sorted(add):
            self.E.add((u,l,s,v));self.out[u][l].add((s,v));self.pred[v][l].add((u,s));self.by[l].add((u,l,s,v))
    def arcs(self,p,back=False):
        x,y,z=p
        I=self.pred if back else self.out
        X,Y=I[x],I[y]
        def origin(g,s,v):
            return (v,s,g) if back else (g,s,v)
        def edge(g,l,sv):
            v,s=sv if back else sv[::-1]
            u,s,w=origin(g,s,v)
            return (u,l,s,w),v,s
        for l in sorted((X.keys()&Y.keys())-{''}):
            for sx,sy in product(sorted(X[l]),sorted(Y[l])):
                ex,v,s=edge(x,l,sx);ey,w,t=edge(y,l,sy)
                yield (v,w,z^s^t),(ex,ey)
        for sx in sorted(X.get('',())):
            ex,v,s=edge(x,'',sx);yield (v,y,z^s),(ex,None)
        for sy in sorted(Y.get('',())):
            ey,w,s=edge(y,'',sy);yield (x,w,z^s),(None,ey)

class Witness:
    def __init__(self,E,roots):
        self.m=Model(E);self.roots=frozenset(roots)
        self.parent={};self.children=defaultdict(set);self.users=defaultdict(set)
        self.right_reached=defaultdict(set);self.left_reached=defaultdict(set)
        self.flood(((s,None,()) for s in sorted(roots)))
    def install(self,s,u,w):
        self.parent[s]=(u,w)
        x,y,p=s;self.right_reached[x].add((y,p));self.left_reached[y].add((x,p))
        if u is not None:self.children[u].add(s)
        for e in w:
            if e is not None:self.users[e].add(s)
    def erase(self,s):
        u,w=self.parent.pop(s)
        x,y,p=s;self.right_reached[x].remove((y,p));self.left_reached[y].remove((x,p))
        if u is not None:self.children[u].discard(s)
        for e in w:
            if e is not None:self.users[e].discard(s)
    def flood(self,seeds):
        q=deque();scanned=0
        for s,u,w in seeds:
            if s in self.parent:continue
            self.install(s,u,w);q.append(s)
        while q:
            u=q.popleft()
            for s,w in self.m.arcs(u):
                scanned+=1
                if s not in self.parent:self.install(s,u,w);q.append(s)
        return scanned
    def update(self,removed,added,roots):
        roots=frozenset(roots)
        # Only broken witness edges or lost explicit roots invalidate a
        # retained proof. The witness forest is independent of graph cycles.
        I=set(self.roots-roots)
        for edge in removed:I.update(self.users[edge])
        q=deque(I)
        while q:
            u=q.popleft()
            for v in self.children[u]:
                if v not in I:I.add(v);q.append(v)
        for v in I:self.erase(v)
        self.m.change(removed,added);self.roots=roots
        # The true old unaffected set can still seed new discoveries. An
        # unchanged arc that leaves it either enters I, or could not have
        # been an old reachable arc. Only changed originals can lead to
        # a previously unreachable state from a retained old state.
        seeds=[(r,None,()) for r in sorted(roots) if r not in self.parent]
        # Local incoming product index for witness-invalidated nodes.
        looked=0
        for v in sorted(I):
            if v in roots:continue
            for u,w in self.m.arcs(v,back=True):
                looked+=1
                if u in self.parent:seeds.append((v,u,w));break
        # Pair all added originals against the revised installed label.
        # Reading R happens before installing any seeds.
        for e in sorted(added):
            x,l,s,v=e
            if not l:
                for y,p in sorted(self.right_reached[x]):
                    seeds.append(((v,y,p^s),(x,y,p),(e,None)))
                for y,p in sorted(self.left_reached[x]):
                    seeds.append(((y,v,p^s),(y,x,p),(None,e)))
            else:
                for f in sorted(self.m.by[l]):
                    y,_,t,w=f
                    for p in (0,1):
                        if (x,y,p) in self.parent:seeds.append(((v,w,p^s^t),(x,y,p),(e,f)))
                        if (y,x,p) in self.parent:seeds.append(((w,v,p^s^t),(y,x,p),(f,e)))
        expanded=self.flood(seeds)
        return len(I),looked,expanded

def direct(E,roots):
    # Independent, order-insensitive least fixed point.
    R=set(roots)
    while True:
        J=set(R)
        for x,y,p in R:
            for u,l,s,v in E:
                if x!=u:continue
                if l:
                    J.update((v,w,p^s^t) for a,k,t,w in E if y==a and l==k)
                else:J.add((v,y,p^s))
            J.update((x,w,p^t) for a,l,t,w in E if a==y and not l)
        if J==R:return R
        R=J

def dred(E0,E1,R0,R1,old):
    # Generic finite reachability instantiation of overdelete/rederive:
    # find every consequence of a removed support and retain old facts
    # outside that cone, then resaturate under the revised relation.
    prior=Model(E0);D=set(E0)-set(E1)
    lose=set(R0)-set(R1)
    for u in old:
        for v,w in prior.arcs(u):
            if D.intersection(w):lose.add(v)
    q=deque(lose)
    while q:
        u=q.popleft()
        for v,w in prior.arcs(u):
            if v not in lose:lose.add(v);q.append(v)
    return direct(E1,(set(old)-lose)|set(R1)),len(lose)

def audit(N,E,R):
    assert set(N.parent)==direct(E,R)
    for v in N.parent:
        u=v; seen=set()
        while u is not None:
            assert u not in seen;seen.add(u)
            x,arc=N.parent[u]
            if x is None:assert u in R
            else:assert (u,arc) in tuple(N.m.arcs(x))
            u=x
def main():
    rng=Random(1285); checked=0
    for n in (2,3,4,5,6):
        U=list(product(range(n),('a','b',''),range(2),range(n)))
        X=list(product(range(n),range(n),range(2)))
        for _ in range(100):
            E=set(rng.sample(U,n+5));R={(0,0,0)}
            w=Witness(E,R);audit(w,E,R)
            for j in range(5):
                prior=set(E);old=frozenset(w.parent);prevR=set(R)
                E.difference_update(rng.sample(sorted(E),3));E.update(rng.sample(U,3))
                if j%2==0:R=set(rng.sample(X,rng.randrange(1,4)))
                w.update(prior-E,E-prior,R);audit(w,E,R)
                assert set(w.parent)==dred(prior,E,prevR,R,old)[0]
                checked+=1
    # A disconnected signed cycle continues to supply internal counts
    # after losing its only rooted entry; it has no physical trace.
    E={(0,'a',0,1),(1,'a',0,2),(2,'a',1,1),(0,'b',0,3)}
    R={(0,0,0)};w=Witness(E,R)
    assert {p for x,y,p in w.parent if x==y==1}=={0}
    retained=(3,3,0);old=w.parent[retained]
    E.remove((0,'a',0,1))
    n,_,_=w.update({(0,'a',0,1)},set(),R);audit(w,E,R)
    assert n and set(w.parent)=={(0,0,0),retained} and w.parent[retained]==old
    # Equal product endpoints can have different supporting source arcs.
    # Breaking one saved witness is a reason to rederive, not drop the endpoint.
    E={(0,'a',0,1),(0,'b',0,1)};w=Witness(E,R)
    saved=w.parent[(1,1,0)][1][0];E.remove(saved)
    w.update({saved},set(),R);audit(w,E,R);assert (1,1,0) in w.parent
    # Many independent routes need not be withdrawn if the removed
    # alternative is not used by any retained rooted witness.
    E={(0,'a',0,1),(0,'b',0,1)}|{(j,'a',0,j+1) for j in range(1,32)}
    old=E.copy();w=Witness(old,R);keep=dict(w.parent)
    E.remove((0,'b',0,1))
    c,_,_=w.update({(0,'b',0,1)},set(),R);audit(w,E,R)
    D,m=dred(old,E,R,R,set(keep))
    assert set(w.parent)==D and c==0 and m==32
    # Fair distinction: if the chosen witness is removed, all 32
    # descendants may be overdeleted even though an alternative exists.
    w=Witness(old,R);E=old-{(0,'a',0,1)}
    c,_,_=w.update({(0,'a',0,1)},set(),R);audit(w,E,R)
    assert c==32
    print('Alternate paths can avoid withdrawing 32 stored witnesses; losing the chosen support can invalidate all 32')
    print(checked,'mixed signed updates match recomputation and delete/rederive')
    print('Retirement removes unsupported cycles and rederives alternate witnesses')
if __name__=='__main__':main()
