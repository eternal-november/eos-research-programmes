"""Two-sender two-bank local policy solver, with exact SCC and explicit worlds."""
from itertools import product
from random import Random

def problem(worlds):
    keys=sorted({(i,w[i]) for w in worlds for i in (0,1)})
    ids={a:i for i,a in enumerate(keys)}
    cl=[]
    for a,b,N0,N1,S in worlds:
        x,y=ids[0,a],ids[1,b]
        # Force one action for each local view and reject unsupported
        # routes in any compatible actual authority mode.
        for i,L in ((x,N0),(y,N1)):
            for v in (0,1):
                if v not in L:cl.append(((i,1-v),(i,1-v)))
        for v in S:cl.append(((x,v),(y,v)))
    return keys,cl

def solve(worlds):
    keys,clauses=problem(worlds);n=2*len(keys)
    graph=[[] for _ in range(n)];back=[[] for _ in range(n)]
    def edge(a,b):
        graph[a].append(b);back[b].append(a)
    for (i,v),(j,w) in clauses:
        a,b=2*i+v,2*j+w
        edge(a^1,b);edge(b^1,a)
    todo=[];seen=set()
    def visit(i):
        if i in seen:return
        seen.add(i)
        for v in graph[i]:visit(v)
        todo.append(i)
    for i in range(n):visit(i)
    c=[-1]*n
    def mark(i,g):
        if c[i]>=0:return
        c[i]=g
        for v in back[i]:mark(v,g)
    for g,i in enumerate(reversed(todo)):mark(i,g)
    if any(c[i]==c[i^1] for i in range(0,n,2)):return None
    va=[int(c[2*i+1]>c[2*i]) for i in range(len(keys))]
    assert all(va[i]==v or va[j]==w for (i,v),(j,w) in clauses)
    return dict(zip(keys,va))

def eligible(pol,worlds):
    for a,b,N0,N1,S in worlds:
        x,y=pol[0,a],pol[1,b]
        if x not in N0 or y not in N1 or not S<={x,y}:return False
    return True
def brute(worlds):
    keys,_=problem(worlds)
    return any(eligible(dict(zip(keys,z)),worlds) for z in product((0,1),repeat=len(keys)))

def fixture(report):
    return [(m, m if report else 0,{m},{0,1},{0,1}) for m in (0,1)]

def main():
    rng=Random(9927);sets=[{0},{1},{0,1}]
    for _ in range(750):
        ws=[(rng.randrange(3),rng.randrange(3),rng.choice(sets),rng.choice(sets),rng.choice(sets))
            for _ in range(rng.randrange(1,9))]
        out=solve(ws)
        assert (out is not None)==brute(ws)
        if out is not None:assert eligible(out,ws)
    assert all(solve([w]) is not None for w in fixture(False))
    assert solve(fixture(False)) is None and solve(fixture(True)) is not None
    print("750 exact private-policy comparisons; separate valid worlds do not imply a common private rule")
if __name__=="__main__":main()
