from math import inf
from itertools import product
from pathlib import Path
from subprocess import check_output
from radio_io import Radio
HERE=Path(__file__).resolve().parent

def reach(n,edges,initial):
    available={initial}
    while True:
        old=len(available)
        available|={j for i,j,w in edges if i in available}
        if len(available)==old:return available

def minimum(n,edges,starts):
    values=[0 if i in starts else inf for i in range(n)]
    # After passing the simple-path bound, further improvement witnesses
    # a reachable negative cycle. Infinite other states do not contribute.
    for step in range(n):
        nxt=values[:]
        for i,j,w in edges:nxt[j]=min(nxt[j],values[i]+w)
        if nxt==values:return min(values)
        values=nxt
    return -inf

def limits(n,edges,initial):
    Q=reach(n,edges,initial)
    rel=tuple((i,j,w) for i,j,w in edges if i in Q)
    return (-minimum(n,rel,{initial}),-minimum(n,rel,Q))

def check_on_finite_bank(n,edges,initial,x,c):
    seen={(initial,x)}
    while True:
        reached=set(seen)
        for i,q in seen:
            for u,v,w in edges:
                if i!=u:continue
                a=min(c,q+w)
                if a<0:return False
                reached.add((v,a))
        if seen==reached:return True
        seen=reached

def suite():
    import random
    r=random.Random(1260);runs=0
    for n in range(1,7):
        for _ in range(300):
            e=tuple((i,j,r.choice((-3,-1,1,3))) for i in range(n) for j in range(n) if r.random()<.30)
            a,b=limits(n,e,0)
            for C in range(8):
                for x in range(C+1):
                    assert check_on_finite_bank(n,e,0,x,C)==(x>=a and C>=b)
                    runs+=1
    print(runs,"exact graph bounds checked against complete finite reserve-state reachability")

def earn(k):
    amount=0
    for i in range(k):
        z=tuple(map(float,check_output([HERE/"plant","recuperate"],text=True).split()))
        assert z[0]==0 and z[2:]==(1,1,2)
        amount+=int(z[3])
    return amount

def consume(cap,d,u):
    r=Radio(5);q=cap;k=0;cycles=cap+2
    try:
        while k<cycles:
            if q<d:break
            p=b"X"*d
            packet=r.send(str(2*k+0.125),"A","J",p,k==0)
            assert packet[:3]==((1,0,None) if k==0 else (1,1,p))
            q=min(cap,q-d+earn(u))
            k+=1
        assert r.send(str(2*k+0.75),"Side","Far",b"G")[:3]==(1,1,b"G")
        return k;
    finally:r.close()

def native():
    for cap,(d,u) in product((2,3,5,8),((1,1),(2,2),(2,1))):
        e=((0,1,-d),(1,0,u))
        assert limits(2,e,0)==((d,d) if u>=d else (inf,inf))
        assert consume(cap,d,u)==(cap+2 if u>=d else cap-1)
    print("12 native scoped loops: matched pairs recur; a reachable cross-pair spends its reserve")
if __name__=="__main__":
    suite();native()
