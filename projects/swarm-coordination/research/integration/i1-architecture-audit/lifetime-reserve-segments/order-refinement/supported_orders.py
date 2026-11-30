from itertools import product
from pathlib import Path
import subprocess
from radio_io import Radio

def supports(words):
    start=set();inside=set()
    for o in words:
        start.update(frozenset(o[:j]) for j in range(len(o)+1))
        inside.update(frozenset(o[j:k]) for j in range(len(o)+1) for k in range(j,len(o)+1))
    return frozenset(start),frozenset(inside)

def threshold(w,A,B):
    val=lambda K:sum(w[i] for i in K)
    return max(-val(K) for K in A),max(-val(K) for K in B),max(val(K) for K in A)

LEFT=(0,2,1,3);RIGHT=(2,0,3,1);CROSS=(2,0,1,3)
A=(LEFT,RIGHT);M=(*A,CROSS)
W=(-2,-2,1,1)

def native(o,cap):
    q=cap;r=Radio(6);history=[]
    try:
        for t,i in enumerate(o,1):
            if i<2:
                if q<2:break
                d=b"rA" if i==0 else b"rB"
                z=r.send(str(t/8),"A" if i==0 else "B","J",d,i==0)
                assert z[:3]==((1,0,None) if i==0 else (1,1,d));q-=2
            else:
                vals=tuple(map(float,subprocess.check_output([Path(__file__).with_name("plant"),"recuperate"],text=True).split()))
                assert vals[0]==0 and vals[2:]==(1,1,2)
                q=min(cap,q+int(vals[3]))
            history.append(q)
        assert r.send("0.75","Side","Far",b"G")[:3]==(1,1,b"G")
        return tuple(history),len(history)==4
    finally:r.close()

def main():
    x=supports(A);y=supports(M)
    assert x[0]==y[0] and x[1]!=y[1] and y[1]-x[1]=={frozenset((0,1))}
    assert threshold(W,*x)==(3,3,1) and threshold(W,*y)==(3,4,1)
    assert native(LEFT,3)==((1,2,0,1),True)
    assert native(RIGHT,3)==((3,1,2,0),True)
    assert native(CROSS,3)==((3,1),False)
    assert all(native(o,4)[1] for o in M)
    # All interval incidence vectors are exposed in the unrestricted signed
    # weight family by a sign assignment; restricted event types need not.
    count=0
    for k in y[1]:
        w=tuple(-1 if i in k else 1 for i in range(4))
        score=lambda j:-sum(w[i] for i in j)
        assert all(score(k)>score(j) for j in y[1] if k!=j);count+=1
    print("equal prefix families: same starting-reserve demand and crest")
    print("one new co-occurring interval requires cap four instead of three; six native controls")
    print(count,"interval incidence exposure witnesses for unrestricted signed weights")
if __name__=="__main__":main()
