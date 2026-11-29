"""Exact residual cap answers, not an approximation of posterior odds."""
from bisect import bisect_left
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

T=F(5,4)
LETTERS={"A":(1,0,F(2)),"a":(1,0,F(1,2)),
         "B":(0,1,F(3)),"b":(0,1,F(1,3)),
         "x":(1,0,F(1)),"y":(0,1,F(1))}
QUOTAS=(1,1)
def odds(n,a,b):
    return F(2)*F(2)**(2*a-n[0])*F(3)**(2*b-n[1])
def advance(s,x):
    i,j,m=LETTERS[x]
    assert i<=s[0] and j<=s[1]
    return (s[0]-i,s[1]-j),m

def permitted(s):
    return [x for x,(a,b,m) in LETTERS.items() if a<=s[0] and b<=s[1]]

@lru_cache(None)
def boundaries(s,cap=T):
    ks={cap}
    for x in permitted(s):
        t,q=advance(s,x)
        ks.update(z/q for z in boundaries(t,cap))
    return sorted(ks)

def export(s,o):
    return bisect_left(boundaries(s),o)

def ask(s,cell):
    return cell<=bisect_left(boundaries(s),T)

def step(s,cell,x):
    t,m=advance(s,x)
    parent=boundaries(s)
    keys=[k/m for k in boundaries(t)]
    assert all(k in parent for k in keys)
    return t,sum(bisect_left(parent,k)<cell for k in keys)

def path(s,cell,letters):
    for x in letters:
        if x!="-":s,cell=step(s,cell,x)
    return ask(s,cell)

def oracle(od,letters):
    for x in letters:
        if x!="-":od*=LETTERS[x][2]
    return od<=T

def future(s):
    yield ""
    for x in permitted(s):
        t,m=advance(s,x)
        for suffix in future(t):yield x+suffix

def audit():
    for s in ((0,0),(1,0),(1,1),(1,2),(2,2)):
        k=boundaries(s)
        assert len(k)==(2*s[0]+1)*(2*s[1]+1)
        words=list(future(s))
        for n in (4,16,64):
            representatives={}
            for a,b in product(range(n+1),repeat=2):
                o=odds((n,n),a,b)
                representatives.setdefault(export(s,o),o)
            profiles=[]
            for i,o in representatives.items():
                result=tuple(oracle(o,w) for w in words)
                assert all(path(s,i,w)==x for w,x in zip(words,result))
                profiles.append(result)
            assert len(set(profiles))==len(representatives)
            print(s,n,len(k),len(profiles),(len(profiles)-1).bit_length())
    # Same current admission, opposite answer after the same possible A+.
    assert oracle(F(1,2),"")==oracle(F(1),"")
    assert oracle(F(1,2),"A")!=oracle(F(1),"A")
    a,b=F(2,9),F(32,81)
    assert export(QUOTAS,a)==export(QUOTAS,b) and a<=F(1,3)<b
    p,q=F(729,32768),F(6561,32768)
    assert export(QUOTAS,p)==export(QUOTAS,q) and oracle(p,"BB") and not oracle(q,"BB")
    print("changed scope breaks exact reuse: added cap divides old cell; extra B does too")
if __name__=="__main__":audit()
