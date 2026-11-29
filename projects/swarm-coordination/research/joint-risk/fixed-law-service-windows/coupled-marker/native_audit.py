from itertools import product
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
import sys
from marker import histories,evaluate

def parse(path,old):
    projection=set(Path(old).read_text().splitlines())
    atoms=set()
    native=defaultdict(list)
    for line in Path(path).read_text().splitlines():
        name,c,e,b,a,*raw=line.split()
        assert name=='MARKER' and ' '.join(raw) in projection
        assert raw[6:10]==['1','1','1','2'] # D/Q and local displacement
        t,u,o,oldok,r=map(int,raw[1:6])
        c,e,b,a=map(int,(c,e,b,a))
        key=(c,e,t,o,u)
        assert key not in atoms
        atoms.add(key)
        vulnerable=t==o
        marker=(not vulnerable) or u==c
        assert (bool(a),bool(b))==(marker,marker and bool(e))
        native[c,t,e].append((o,vulnerable,oldok==0,r==16,bool(b),F(1,8)))
    assert len(atoms)==64 and all(len(z)==8 for z in native.values())
    return native

def evaluate_mixture(q,native,variant,t,gamma):
    rows=[]
    for e,g in enumerate((1-gamma,gamma)):
        rows.extend((*x[:-1],x[-1]*g) for x in native[variant,t,e])
    return evaluate((q,q),rows)

def check(native):
    tested=0
    for g in (F(0),F(1,8),F(1,4),F(1,2),F(3,4),F(1)):
        for alpha in (F(0),F(1,4),F(1,2),F(3,4),F(1)):
            if g==1:
                x=1
                y=alpha
            elif g==0:
                x=alpha
                y=0
            else:
                x=min(F(1),alpha/(1-g))
                y=(alpha-(1-g)*x)/g
            q_d=(x,y)
            q_s=(alpha,1)
            q_b=(alpha,alpha)
            cap=F(1,4)+alpha/8
            w_d=(2*x+3*alpha)/8
            w_s=(5*alpha+4*g*(1-alpha))/8
            w_b=5*alpha/8
            for t in (0,1):
                assert evaluate_mixture(q_d,native,1,t,g)==(cap,w_d)
                assert evaluate_mixture(q_s,native,2,t,g)==(cap,w_s)
                assert all(evaluate_mixture(q_b,native,c,t,g)==(cap,w_b) for c in (1,2))
            for x,y in product((F(0),F(1,4),F(1,2),F(3,4),F(1)),repeat=2):
                r=(1-g)*x+g*y
                zs=[evaluate_mixture((x,y),native,c,0,g) for c in (1,2)]
                assert zs==[(F(1,4)+r/8,(2*x+3*r)/8),(F(1,4)+x/8,(x+4*r)/8)]
                if zs[0][0]<=cap: assert zs[0][1]<=w_d
                if zs[1][0]<=cap: assert zs[1][1]<=w_s
                if all(z[0]<=cap for z in zs): assert min(z[1] for z in zs)<=w_b
                tested+=1
            if alpha==F(1,2):
                print('early fraction',g,'known danger',w_d,'known nonfailure',w_s,'either coupling',w_b)
    print('exact timing mixture decisions',tested)

if __name__=='__main__':
    check(parse(*sys.argv[1:]))
