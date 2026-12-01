"""Forward enumeration between actual observation refinements and custody."""
from local_family_policy_probe import *

def reference(H,C,E):
    @cache
    def berth(i,r):return F if r and F in adj(i,B) else B
    @cache
    def view(h,p,post):
        return tuple(q for q in adj(h[0],p) if not post or edge(p,q) not in graph_law(h[0],True))
    @cache
    def reach(t,p,H,post):
        # This search enumerates prefixes across identical signatures instead
        # of building a policy recursively at every tick. Every strict
        # refinement is handed off as a complete subproblem.
        frontier={p}
        for clock in range(t,(E if post else C)+1):
            later=set()
            for q in frontier:
                if post and q==A:return True
                fibers={}
                for h in H:fibers.setdefault(view(h,q,post),[]).append(h)
                if len(fibers)>1:
                    if all(reach(clock,q,tuple(f),post) for f in fibers.values()):return True
                    continue
                if clock>=(E if post else C):continue
                if not post and q!=A:
                    yes=tuple(h for h in H if visible(h[0],q,berth(*h),True))
                    no=tuple(h for h in H if h not in yes)
                    if yes and reach(clock+1,q,yes,True) and (not no or reach(clock+1,q,no,False)):return True
                steps=next(iter(fibers))
                excluded={berth(*h) for h in H}
                later.update(set(steps)-excluded)
                later.add(q)
            frontier=later
        return False
    return reach(0,A,H,False)

if __name__=="__main__":
 cases=[
    (tuple((k,True) for k in (0,1,2)),(8,9,10),(30,31,32)),
    (tuple((k,True) for k in (0,1,2,3)),(18,19,20),(36,37,38)),
    (((2,False),(2,True)),(6,7,8,9),(12,13,14,15)),
    (((1,False),(1,True)),(30,31,32),(60,61,62)),
 ]
 n=0
 for H,CC,EE in cases:
    for c,e in product(CC,EE):
        x=family_solve(c,e,H) is not None
        y=reference(H,c,e)
        assert x==y,(H,c,e,x,y)
        n+=1
 print(n,"matched independent forward viability checks across deadlines and held receiver permissions")
