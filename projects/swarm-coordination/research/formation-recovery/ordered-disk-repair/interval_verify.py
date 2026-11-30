"""Exact ordered-disk result against general cut enumeration."""
from itertools import combinations, product
from localgraph import Graph, connected

nchecks=0
for n in range(2,7):
    for gaps in product((1,2,3),repeat=n-1):
        x=[0]
        for g in gaps:x.append(x[-1]+g)
        for r in range(1,7):
            G=Graph()
            G.add_nodes_from(range(n))
            G.add_edges_from((i,j) for i,j in combinations(range(n),2) if x[j]-x[i]<=r)
            # It suffices to test exactly k-1 failed vertices because smaller
            # separators can be extended preserving one survivor on each side.
            for k in range(1,n):
                bad=next((S for S in combinations(range(n),k-1)
                          if not connected(G,S)),None)
                first=next((i for i in range(n-k) if x[i+k]-x[i]>r),None)
                assert (bad is None)==(first is None)
                if first is not None:assert not connected(G,range(first+1,first+k))
                nchecks+=1

# Off-rail falsifier (centimetres): an actual cycle meets k=2 despite
# one two-hop span in the x-sorted order not being a disk edge.
p=((0,0),(3,100),(100,100),(103,0)); r=110
disk=lambda i,j:sum((a-b)**2 for a,b in zip(p[i],p[j]))<=r*r
G=Graph();G.add_nodes_from(range(len(p)))
G.add_edges_from((i,j) for i,j in combinations(range(len(p)),2) if disk(i,j))
assert all(connected(G,(i,)) for i in range(len(p))) and not disk(0,2)
print(nchecks,'exact ordered-disk deletion checks; off-rail transfer fails')
