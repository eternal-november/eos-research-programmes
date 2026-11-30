"""Joint greatest profile for old difference constraints and a monotone suffix."""
from fractions import Fraction as F
from itertools import product
ROOT='z'

def largest(V,arcs):
    # All coordinates are upper-bounded by paths from the fixed zero.
    m={a:None for a in V};m[ROOT]=F(0)
    for i in range(len(V)):
        changed=False
        for a,b,c in arcs:
            z=m[a]
            if z is not None and (m[b] is None or m[b]>z+c):
                m[b]=z+c;changed=True
        if not changed:
            assert all(x is not None for x in m.values()) and m[ROOT]==0
            return m
    return None

def repair(start,goal,knots,delta,wait,independent=False):
    n=len(knots);V={ROOT}|{(j,a) for j in range(n) for a in range(2)}
    law=[]
    def point(j,a,y):law.extend([(ROOT,(j,a),y),((j,a),ROOT,-y)])
    for i in range(2):point(0,i,start[i]);point(n-1,i,goal[i])
    for j in range(n):
        if not independent:law.append(((j,1),(j,0),-delta))
        if wait is not None and knots[j]<=wait:
            law.append((ROOT,(j,1),F(3)))
    for j,t in enumerate(knots[1:],1):
        dt=t-knots[j-1]
        for a in range(2):
            law.extend([((j,a),(j-1,a),dt),((j-1,a),(j,a),dt)])
    r=largest(V,law)
    return None if r is None else [(t,r[j,0],r[j,1]) for j,t in enumerate(knots)]

def release(path,threshold):
    if path is None:return None
    for i in range(len(path)-1,-1,-1):
        t,x,y=path[i]
        if x+y<threshold:
            if i==len(path)-1:return None
            t2,x2,y2=path[i+1]
            assert x2+y2>=threshold
            return t+(t2-t)*(threshold-x-y)/(x2+y2-x-y)
    return path[0][0]

def at(p,t):
    for (z,a,b),(u,c,d) in zip(p,p[1:]):
        if z<=t<=u:
            q=(t-z)/(u-z);return a+q*(c-a),b+q*(d-b)
    raise AssertionError(t)

def grid(start,goal,T,H,spacing,h):
    # Full reachability in both coordinates without longest/shortest path.
    # Lattice controls are integer at knots, exact for these integral-scaled
    # difference inputs. Retain only states admitting the old final duties.
    if goal[1]-goal[0]<spacing or h is not None and T<=h and goal[1]>3*H:return None
    u={goal};paths=[u]
    for t in reversed(range(T)):
        q=set()
        for a,b in u:
            for x,y in product(range(a-1,a+2),range(b-1,b+2)):
                if y-x<spacing or h is not None and t<=h and y>3*H:continue
                q.add((x,y))
        u=q;paths.append(u)
    f={start};ans=[];supports=paths[::-1]
    for t,S in enumerate(supports):
        f &= S
        if not f:return None
        ans.append((max(i for i,_ in f),max(j for _,j in f)))
        q=set()
        for a,b in f:
            q.update(product(range(a-1,a+2),range(b-1,b+2)))
        f=q
    return ans

def main():
    n=0;H=2;T=8
    ts=tuple(F(j,H) for j in range(T+1))
    for b,ge,spacing,hold in product(range(2,7),range(6,12),range(0,6),(None,2,3,4,5)):
        start=(0,b);goal=(ge-4,ge)
        r=repair(tuple(F(x,H) for x in start),tuple(F(x,H) for x in goal),ts,F(spacing,H),None if hold is None else F(hold,H))
        q=grid(start,goal,T,H,spacing,hold)
        assert (r is None)==(q is None)
        if r:
            assert [(int(a*H),int(b*H)) for _,a,b in r]==q
        n+=1
    fixed=repair((1,3),(3,5),(F(1),F(2),F(4)),2,F(2))
    naive=repair((1,3),(3,5),(F(1),F(2),F(4)),2,F(2),True)
    assert release(fixed,5)==F(5,2) and release(naive,5)==2
    print(n,'exact two-owner profiles agree with a full independently enumerated grid')
    print('one qualified greatest joint path handles every monotone capacity threshold')
    print('individual greatest paths at cut 2 suggest release; joined physical clearance postpones it to 5/2')
if __name__=='__main__':main()
