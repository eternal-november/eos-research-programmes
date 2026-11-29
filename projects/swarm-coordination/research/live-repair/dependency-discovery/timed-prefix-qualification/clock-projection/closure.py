"""Simple temporal network of qualified fixed-rate clock comparisons."""

class Inconsistent(ValueError): pass

def close(nodes,edges):
    # edge u,v,c means theta[v]-theta[u] <= c.
    p={(i,i):0 for i in nodes}
    for u,v,c in edges:
        p[u,v]=min(p.get((u,v),c),c)
    for k in nodes:
        for i in nodes:
            if (i,k) not in p:continue
            for j in nodes:
                if (k,j) not in p:continue
                x=p[i,k]+p[k,j]
                p[i,j]=min(x,p.get((i,j),x))
    if any(p[i,i]<0 for i in nodes):raise Inconsistent("no common clock assignment")
    return p

def projection(matrix,remaining):
    return [(i,j,matrix[i,j]) for i in remaining for j in remaining if (i,j) in matrix]

def extend(matrix,retained):
    # All test graphs are finitely bounded and mutually reachable.
    nodes={v for _,v in matrix}
    for u,a in retained.items():
        for v,b in retained.items():
            if b-a>matrix[u,v]:raise Inconsistent("outside projected clock relation")
    q={v:min(a+matrix[u,v] for u,a in retained.items()) for v in nodes}
    assert all(q[v]==a for v,a in retained.items())
    assert all(q[v]-q[u]<=w for (u,v),w in matrix.items())
    return q

def possible_relative(matrix,receiver,source):
    return (-matrix[source,receiver],matrix[receiver,source])

def qualification(matrix,receiver,local_time,rows):
    """Rows in rank order: immutable interval and its certified clock era."""
    for key,era,start,end in rows:
        a,b=possible_relative(matrix,receiver,era)
        lo,hi=local_time+a,local_time+b
        if hi<start or end<=lo:continue
        if start<=lo and hi<end:return ("qualified",key)
        return ("uncertain",None)
    return ("qualified",None)
