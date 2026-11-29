"""Local exact-one issue for co-attained information cells and source bans."""
from collections import defaultdict, deque
from itertools import product

def orient(rows):
    graph=defaultdict(set); banned=set()
    for a,b,enabled in rows:
        A=(0,a);B=(1,b)
        graph[A].add(B);graph[B].add(A)
        if not enabled&1:banned.add(A)
        if not enabled&2:banned.add(B)
    result={}
    for v in graph:
        if v in result:continue
        seen={v}; todo=deque([v]); prior={}
        while todo:
            u=todo.popleft()
            for w in graph[u]-seen:
                seen.add(w);prior[w]=u;todo.append(w)
        forced={s for s,_ in seen if (s,_) in banned}
        if len(forced)>1:return None
        on=1-next(iter(forced)) if forced else 0
        result.update({a:int(a[0]==on) for a in seen})
    return result

def exact(rows):
    A=sorted({a for a,_,_ in rows}); B=sorted({b for _,b,_ in rows})
    for xs in product((0,1),repeat=len(A)+len(B)):
        x=dict(zip(A,xs));y=dict(zip(B,xs[len(A):]))
        if all(x[a]+y[b]==1 and (e&1 if x[a] else e&2) for a,b,e in rows):
            return {(0,a):x[a] for a in A}|{(1,b):y[b] for b in B}
    return None

def check():
    count=0; can_repair=0; repair_strict=0
    for vals in product(range(5),repeat=4):
        rows=[]
        for i,j in enumerate(vals):
            for e in (() if j==0 else (1,2) if j==4 else (j,)):
                rows.append((i//2,i%2,e))
        if not rows:continue
        coarse=orient(rows)
        assert (coarse is None)==(exact(rows) is None)
        if coarse:
            assert all(coarse[0,a]+coarse[1,b]==1 and (e&1 if coarse[0,a] else e&2)
                       for a,b,e in rows)
        good=all(all(e&1 for _,z,e in rows if z==b) or all(e&2 for _,z,e in rows if z==b) for b in (0,1))
        # Oracle-bound refinement: grant A arbitrary source-distinguishable
        # bits, B still uses its original view. Actual supplier below is
        # required to compute its particular bit from a current plant read.
        refined=any(exact([(2*a+v,b,e) for (a,b,e),v in zip(rows,lab)]) is not None
                    for lab in product((0,1),repeat=len(rows)))
        assert refined==good
        count+=1;can_repair+=refined;repair_strict+=refined and coarse is None
    print(f'{count} supports: unrestricted one-sided split possible {can_repair}, newly feasible {repair_strict}')
if __name__=='__main__':check()
