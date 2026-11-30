from fractions import Fraction as F
from itertools import product
from math import sqrt
import subprocess
from pathlib import Path

HERE=Path(__file__).resolve().parent
HZ,T,GAMMA=6144,8448,192
h=F(1,HZ)
L=F(5,8)

def gap(c):return HZ if c=='interleaved' else T-GAMMA

def continuum(k,c):
    t=k*h
    return F(1,2)+t/2-t*t/8+(t*F(1,64) if c=='interleaved' else 0)

def discrete(k,c):
    # Exact beginning-of-step impulse then position-use law, no float
    # Box2D output is imported here. Both demands are fully worked off.
    high,low=F(1),F(1,3)
    dh=dl=F(0)
    for t in range(T):
        if gap(c)<=t<gap(c)+GAMMA:continue
        if t<k:r=s=h/2
        else:r=min(h,high);s=min(h-r,low)
        high-=r;low-=s;assert high>=0 and low>=0
        dh+=t*h*r;dl+=t*h*s
    assert high==low==0
    return dh,dl

def native(order,c,k,grant,method):
    argv=[str(HERE/'plant'),str(order),c,str(k),grant,method]
    raw=subprocess.check_output(argv,text=True).split()
    tag,reads,cross=map(int,raw[:3])
    a=tuple(map(float,raw[3:]))
    assert len(a)==9 and abs(a[-1]-1/32)<1e-6
    return tag,reads,cross,a

def main():
    roots=2-sqrt(3),(33-sqrt(833))/16
    assert F(1,4)<roots[1]<F(17,64)<roots[0]<F(9,32)
    lanes=('tail','interleaved');cases=(0,1536,1632,1728)
    bench=0
    for c,k in product(lanes,cases):
        mh,ml=discrete(k,c)
        exact=continuum(k,c)<=L
        assert ml<L and (mh<=L)==exact and abs(mh-continuum(k,c))<h
        prefixes=set();shown=[]
        for order,method in product((0,1),('ratio','direct')):
            tag,reads,cross,a=native(order,c,k,'held',method)
            assert reads==T-k and (cross==-1)==exact and max(a[6:8])<3e-5
            prefixes.add(tag)
            d=k*h; pos=d-d*d/4
            assert abs(a[order]-float(pos))<4e-5
            assert abs(a[2+order]-float(1-d/2))<5e-5
            if method=='direct':assert abs(a[4+order]-float(mh))<2.5e-4
            if order==0:shown.append(round(a[4],6))
            bench+=1
        assert len(prefixes)==1
        # Same signal time, even different plant impulses and hidden future
        # capacity, yields byte-identical pre-observation command identity.
        assert prefixes=={native(1,lanes[1-lanes.index(c)],k,'held','ratio')[0]}
        print(c,k,'clearance+stop' if exact else 'stop only',str(continuum(k,c)),*shown)
    for c,order in product(lanes,(0,1)):
        x=native(order,c,1536,'withheld','ratio')
        assert x[1]==0 and x[2]>0 and max(x[3][6:8])>.7
        bench+=1
    print(bench,'counted active and withheld source runs, incumbent impulse retained')
    print('continuous reveal limits:',*(round(x,8) for x in roots))
if __name__=='__main__':main()
