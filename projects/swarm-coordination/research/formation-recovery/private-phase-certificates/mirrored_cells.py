"""Two mirrored strip cells; exact constructive product and direct lower bound."""
from fractions import Fraction as Q
from itertools import product

def permitted(x,y,side):
    return 0<=x<=3 and -1<=y<=1 and (x<=1 or x>=2 or y==side)

def plan(reveal,deadline):
    # Coordinates (x,y) of the same scout coincide while the cause is
    # hidden. The lower and upper half also retain the same x schedule
    # afterward; branching is needed only on y.
    leave=max(Q(1),reveal+1)
    if deadline<leave+2:return None
    return {side:((Q(0),Q(0),Q(0)),(reveal,min(Q(1),reveal),Q(0)),
                  (leave,Q(1),Q(side)),(leave+1,Q(2),Q(side)),
                  (leave+2,Q(3),Q(0)),(deadline,Q(3),Q(0)))
            for side in (-1,1)}

def at(tape,t):
    for (u,x,y),(v,a,b) in zip(tape,tape[1:]):
        if u<=t<=v and v>u:
            return x+(a-x)*(t-u)/(v-u),y+(b-y)*(t-u)/(v-u)
    raise AssertionError(t)

def verify(curves,s,T):
    breaks=sorted({t for p in curves.values() for t,_,_ in p})
    assert breaks[0]==0 and breaks[-1]==T and s in breaks
    for a,b in zip(breaks,breaks[1:]):
        ends={key:[at(p,t) for t in (a,b)] for key,p in curves.items()}
        if b<=s:assert ends[-1]==ends[1]
        for key,((x,y),(u,v)) in ends.items():
            assert max(abs(u-x),abs(v-y))<=b-a
            # One shared product seam must be a seam of the phase
            # polyhedra, not an arbitrary later world-specific crossing.
            same_cell=max(x,u)<=1 or min(x,u)>=2 or y==v==key
            assert same_cell and all(permitted(*p,key) for p in ends[key])

def main():
    n=pos=0
    for a,b in product(range(21),range(31)):
        s,T=Q(a,10),3+Q(b,10)
        r=plan(s,T)
        # Any common state at reveal has y in [-1,1]; the sum of the
        # distances to +/-1 is 2, so one branch needs at least one
        # unit before leaving the left component. The 2 remaining
        # units of longitudinal displacement cannot be skipped.
        exact=T>=3 and T-s>=3
        assert bool(r)==exact
        if r:verify(r,s,T);pos+=1
        n+=1
    print(n,"mirrored nonconvex schedules; verified phase chords",pos)

if __name__=="__main__":main()
