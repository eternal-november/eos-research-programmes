"""Instance of conjunctive transition-based coobservability at one fork.

Compare the two local vetoers at identical information with exhaustive
control-table search. A different interface exposes the joined views.
"""
from itertools import product
from frame import G,image

def audit(rows,which):
    views=({v[i] for v,sign in rows} for i in which)
    idx=[{d:j for j,d in enumerate(sorted(V))} for V in views]
    predicted=[]
    exact=[]
    for action in (0,1):
        required=[{v[i] for v,f in rows if f==action} for i in which]
        predicted.append(all(any(v[i] not in a for i,a in zip(which,required))
                             for v,f in rows if f!=action))
        def implements(M):
            return all(all(m&(1<<at[v[i]]) for i,at,m in zip(which,idx,M))==(f==action) for v,f in rows)
        exact.append(any(implements(M) for M in product(*(range(1<<len(d)) for d in idx))))
    return all(predicted),all(exact)

# Views are (x alone, y alone, both). Neither observer at the base case
# may inspect the other's observation or the post-commit guard return.
base=[((x,y,(x,y)),f) for k,f in G for x,y in [(image((k,f),0),image((k,f),1))]]
foreign=[((x,y,(x,y)),f) for k,f in G for x,y in [(image((k,f),0),image((k,0),1))]]
for rows,which,ok in [(base,(0,1),False),(base,(2,),True),(foreign,(0,1),False),
                      (foreign,(2,),False),(base+foreign,(2,),False)]:
    assert audit(rows,which)==(ok,ok)
print('Five finite coobservability cases match full veto-table search')
