from random import Random
from itertools import product
from bands import Leg, bandset, direct

rnd=Random(923031)
points=0
for k in range(4000):
    a=rnd.randint(-8,8); b=a+rnd.randint(1,12)
    L=rnd.randint(-15,4); D=L+rnd.randint(0,32)
    count=rnd.randint(1,5)
    data=[]
    for _ in range(count):
        chain=[]
        for i in range(rnd.randint(1,6)):
            p=rnd.randint(1,8)
            chain.append(Leg(None if k%7==0 and i==0 else rnd.randint(-24,10),
                             rnd.randint(-12,12),p,rnd.randrange(p)))
        data.append(tuple(chain))
    lo=rnd.randint(-27,2);hi=lo+rnd.randint(0,51)
    g=rnd.randint(1,7);r=rnd.randint(-20,20)
    got=bandset(data,L,D,a,b,lo,hi,r,g)
    model={h for h in range(lo,hi+1) if (h-r)%g==0 and direct(data,L,D,a,b,h)}
    recovered={r+g*j for x,y in got for j in range(x,y+1)}
    assert recovered==model
    points+=hi-lo+1

for e in (2,3,4):
    for aligned in (True,False):
        for g in (1,4):
            scope=[(Leg(8,d+i,4,x),Leg(8,d+j,4,y))
              for d,i,j,x,y in product((8,-16),range(-e,e+1),range(-e,e+1),
                                     range(1 if aligned else 4),range(1 if aligned else 4))]
            got=bandset(scope,24,72,32,48,0,72,0,g)
            expected=tuple(h for h in range(33+e,(41 if aligned else 38)-e) if h%g==0)
            assert tuple(g*j for x,y in got for j in range(x,y+1))==expected
            assert tuple(h for h in range(0,73,g) if direct(scope,24,72,32,48,h))==expected

# Three distinct open interior holes. A min/max-only result authorizes
# forbidden commands even though each receiver's sample test is monotone.
joint=[(Leg(0,d,1,0),Leg(0,d,1,0)) for d in (-300,0,300)]
assert bandset(joint,0,2000,400,600,0,2000)==((0,100),(301,400),(601,700),(901,1700))
row=tuple(Leg(0,0,1,0) for _ in range(8))
large=10**30
assert bandset([row]*60,0,large,400,600,0,large)==((0,400),(601,large))
# Same current answer and row count do not support the same named edit.
x=(Leg(0,0,1,0), Leg(0,0,1,0))
y=(Leg(0,2,1,0), Leg(0,2,1,0))
orig_a={"retired":x,"live":y,"alias":y}
orig_b={"retired":x,"live":y,"alias":x}
scope=(0,20,2,4,0,20)
assert bandset(tuple(orig_a.values()),*scope)==bandset(tuple(orig_b.values()),*scope)
del orig_a["retired"],orig_b["retired"]
assert bandset(tuple(orig_a.values()),*scope)!=bandset(tuple(orig_b.values()),*scope)
assert direct(tuple(orig_a.values()),*scope[:4],3)
assert not direct(tuple(orig_b.values()),*scope[:4],3)
print(f"independent first crossings 4000 cases {points} command probes 12 native-fixture support controls")
print(f"four lawful bands huge integer command range 10^30 represented without enumeration")
print("same compiled bands before named withdrawal, distinct lawful entry after")
