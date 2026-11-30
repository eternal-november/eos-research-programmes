"""Replace same-carrier identity with a qualified relative-axis transport."""
from itertools import product
from frame import G,A,mul,image,prod,ray,decision,Plant,Radio
JALL=frozenset(range(4))

def steps(J,x,y):
    # Return compatible handedness, without reconstructing either full frame.
    if y is None:return {0,1}
    d=(y-x)%4
    return {f for f in (0,1) if ((-1)**f*d)%4 in J}

def full(J,x,y):
    return {mul(a,b) for a,b,t in product(A,G,G)
            if image(t,1) in J and image(b,0)==x
            and (y is None or image(mul(b,t),1)==y)}

def infer(J,x,y):
    return prod(A,{(x,f) for f in steps(J,x,y)})

def fixture(k,f,t,loose,arrives):
    r=Radio(4); owner=Plant(k,f); sensor=Plant(*mul((k,f),t)); calibration=Plant(*t)
    try:
        x=int(owner.op('point',0));y=int(sensor.op('point',1))
        assert x==image((k,f),0) and y==image(mul((k,f),t),1)
        j=int(calibration.op('point',1))
        assert j==image(t,1)
        cert={j,(-j)%4} if loose else {j}
        xx=r.send('.125','A','B',bytes([x]))
        yy=r.send('.250','C','B',bytes([y]))
        bb=r.send('.375','P','B',bytes([sum(1<<i for i in cert)]),not arrives)
        x,y=xx[2][0],yy[2][0]
        J=JALL if bb[2] is None else {j for j in range(4) if (bb[2][0]>>j)&1}
        S=infer(J,x,y); assert S==full(J,x,y)
        v=decision(S)
        assert owner.op('skip' if v is None else 'station',*([] if v is None else [v]))==('owed' if v is None else 'complete')
        assert r.send('.5','Side','B',b'G')[:3]==(1,1,b'G')
        return v
    finally:r.close();owner.close();sensor.close();calibration.close()

def main():
    n=0
    for bits,x,y in product(range(1,16),range(4),[None,*range(4)]):
        J={j for j in range(4) if (bits>>j)&1}
        assert infer(J,x,y)==full(J,x,y);n+=1
    ok=0;rows=0
    for k,f,j,loose,arrived in product((0,1),range(2),range(4),range(2),range(2)):
        t=((j-1)%4,0)
        o=fixture(k,f,t,loose,arrived)
        good=arrived and j%2 and not loose
        assert o==(f if good else None)
        rows+=1;ok+=o is not None
    print(n,'relative-axis summaries match exhaustive latent-frame assignment')
    print(rows,'native distinct-carrier trials;',ok,'qualify the fork; all preserve the old diagnostic')
    print('An independently rotated source suffices when its sampled axis is oriented laterally in the primary frame')
if __name__=='__main__':main()
