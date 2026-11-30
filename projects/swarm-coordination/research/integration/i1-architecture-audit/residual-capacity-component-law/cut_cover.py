"""Exact full-floor test for admitted residual jobs on fixed, separate attempt cuts."""
from collections import defaultdict

def factor(graph):
    """Disjoint components along exact shared capacity tokens, not role names."""
    back=defaultdict(set)
    for demand,choices in graph.items():
        for q in choices:back[q].add(demand)
    seen=set()
    for demand in sorted(graph):
        if demand in seen:continue
        cs={demand};todo=[demand];seen.add(demand)
        for d in todo:
            for q in graph[d]:
                for neighbor in back[q]-seen:
                    todo.append(neighbor);cs.add(neighbor);seen.add(neighbor)
        yield {d:graph[d] for d in sorted(cs)}

def match(graph):
    nodes={};checks=0
    def add(d,seen):
        nonlocal checks
        for q in sorted(graph[d]):
            checks+=1
            if q in seen:continue
            seen.add(q)
            if q not in nodes or add(nodes[q],seen):
                nodes[q]=d;return True
        return False
    for d in sorted(graph):
        if not add(d,set()):return None,checks
    return {d:q for q,d in nodes.items()},checks

def certificate(graph):
    table={};visits=0;size=[]
    for block in factor(graph):
        g,n=match(block)
        visits+=n;size.append(len(block))
        if g is None:return None,visits,size
        table.update(g)
    return table,visits,size

def direct(graph):
    # Deliberately semantic exhaustive control, not a runtime speed baseline.
    stack=sorted(graph)
    def take(i,seen):
        if i==len(stack):return {}
        d=stack[i]
        for q in sorted(graph[d]-seen):
            y=take(i+1,seen|{q})
            if y is not None:return {d:q,**y}
        return None
    return take(0,set())
