"""Exact tiny Graph/vertex+edge connectivity adapter for the scoped source run.
Not NetworkX; exhaustive cuts are deliberately limited to at most four nodes.
"""
from itertools import combinations
class Graph:
    def __init__(self): self.nodes={}
    def add_nodes_from(self,ns):
        for n in ns:self.nodes.setdefault(n,{})
    def add_edges_from(self,edges):
        for a,b in edges:
            self.add_nodes_from((a,b));self.nodes[a][b]=1;self.nodes[b][a]=1
    def add_weighted_edges_from(self,edges):
        self.add_edges_from((a,b) for a,b,_ in edges)
    def neighbors(self,a): return iter(self.nodes[a])
    def has_edge(self,a,b): return b in self.nodes[a]
    def edges(self):return [(a,b) for a in self.nodes for b in self.nodes[a] if a<b]
    def degree(self):return [(n,len(self.nodes[n])) for n in self.nodes]
    def copy(self):
        g=Graph();g.add_nodes_from(self.nodes);g.add_edges_from(self.edges());return g

def connected(g,removed=(),failed=()):
    allowed=set(g.nodes)-set(removed); blocked={frozenset(e) for e in failed}
    if not allowed:return False
    todo=[min(allowed)]; seen=set(todo)
    while todo:
        a=todo.pop()
        for b in g.neighbors(a):
            if b in allowed-seen and frozenset((a,b)) not in blocked:
                seen.add(b);todo.append(b)
    return seen==allowed

def node_connectivity(g):
    assert 2<=len(g.nodes)<=4
    for k in range(len(g.nodes)-1):
        if any(not connected(g,removed) for removed in combinations(g.nodes,k)):return k
    return len(g.nodes)-1

def edge_connectivity(g):
    assert 2<=len(g.nodes)<=4
    e=g.edges()
    return next(k for k in range(len(e)+1) if any(not connected(g,failed=f) for f in combinations(e,k)))
