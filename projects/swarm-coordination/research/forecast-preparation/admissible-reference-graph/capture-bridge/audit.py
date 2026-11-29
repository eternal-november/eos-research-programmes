"""Relative-read graphs including nuisance orientations of capture epochs."""
import sys,json
from collections import Counter,defaultdict
from itertools import product

def parity_path(edges,anchor,target):
    seen={anchor:0};stack=[anchor]
    while stack:
        known=stack.pop()
        for x,y,b in edges:
            if y==known:x,y=y,x
            if x!=known:continue
            val=seen[known]^b
            if y in seen:assert seen[y]==val
            else:seen[y]=val;stack.append(y)
    return seen.get(target)

def view(arm,l,r,h):
    edges=[]
    if l!="-":edges.append(("B","Lab1" if arm==0 else "Main",int(l[1])))
    if r!="-":
        code=int(r[1])
        if arm==4:
            assert r[0]=="M" and code//4==1
            edges.append(("Main","Lab1",(code//2)%2))
        edges.append(("C","Lab1",code%2))
    if h!="-":
        bit=int(h[1])
        edges.append(("Main","Lab1" if bit//2 else "Lab0",bit%2))
    return edges

def direct(edges):
    ans=set()
    keys=("B","C","Main","Lab0","Lab1")
    for v in product(range(2),repeat=len(keys)):
        m=dict(zip(keys,v))
        if all((m[x]^m[y])==b for x,y,b in edges):ans.add(m["B"]^m["C"])
    assert ans
    return next(iter(ans)) if len(ans)==1 else None

def main():
    count=defaultdict(Counter)
    signatures=defaultdict(Counter)
    for line in open(sys.argv[1]):
        if line.startswith("configuration"):
            print(line.rstrip())
            continue
        *xs,l,r,h,d=line.split()
        z,xb,ub,u0,u1,arm,capacity,cut=map(int,xs)
        edges=view(arm,l,r,h)
        guess=parity_path(edges,"B","C")
        assert guess==direct(edges)
        assert guess is None or guess==z
        group=(arm,capacity,cut)
        count[group]["samples"]+=1
        count[group]["side_duty"]+=d=="D423";assert d=="D423"
        count[group]["both"]+=l!="-" and r!="-"
        count[group]["identified"]+=guess is not None
        signatures[group,z][l,r,h]+=1
        if h!="-" and r!="-" and arm==3:
            assert direct(edges) is None
            blind=int(l[1])^int(r[1])^(int(h[1])%2)
            count[group]["if_reusing_stale_bridge_wrong"]+=blind!=z
    for g,v in sorted(count.items()):
        arm,cap,cut=g
        assert v["side_duty"]==v["samples"]
        if arm in (1,3):
            assert signatures[g,0]==signatures[g,1]
        if not cut and ((cap>=4 and arm in (0,2)) or arm==4):
            assert v["identified"]==v["samples"]
        print(g,json.dumps(v,sort_keys=True))
    print("all observational graphs matched the independent explicit-world solver")
if __name__=="__main__":main()
