"""Read length after legal relative probe, not from the evaluator's mode."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import subprocess,sys
from guide import bellman
from live import HERE,MODES,Radio

def path0(h,tau,eps):
    cuts=sorted({F(0),eps/2,min(h/2,tau),tau})
    return [(q,q,6+q-min(h,2*q)) for q in cuts if q<=tau]

def branch(mode,h,t,b,solver):
    dock=F(4 if mode=='plus' else 8)
    if solver:
        edges=[]
        def fixed(a,x):edges.extend([('zero',a,x),(a,'zero',-x)])
        fixed('current',b);fixed('dock',dock)
        edges += [('current','one',1-t),('one','current',1-t),('one','dock',F(2)),('dock','one',F(2))]
        lo,hi=(3,7+h) if mode=='plus' else (7-h,11)
        edges.extend([('zero','one',F(hi)),('one','zero',-F(lo))])
        sol=bellman(edges)
        return None if sol is None else [(F(1),F(1),sol['one']),(F(3),F(1),dock)]
    if abs(dock-b)>3-t:return None
    one=b+(-1 if mode=='plus' else 1)*(1-t)
    return [(F(1),F(1),one),(F(3),F(1),dock)]

def assay(mode,h,eps,eta,delay,noise,rfpath,solver):
    rf=Radio(1)
    p=subprocess.Popen([HERE/'gauged_plant',mode,str(float(6+h))],stdin=subprocess.PIPE,
                       stdout=subprocess.PIPE,text=True)
    decisions=[];trace=[]
    def drive(t,a,b):
        print(*map(lambda x:str(float(x)),(t,a,b)),file=p.stdin,flush=True)
        read=tuple(map(float,p.stdout.readline().split()))
        assert read[:3]==tuple(map(float,(t,a,b))) and read[4]<=6+h+1e-9
        trace.append((t,a,b))
        length=F(read[5]).limit_denominator(16384)
        assert abs(float(length)-read[5])<1e-9
        return length
    try:
        tau=eps/2+delay
        if rfpath=='busy':assert rf.send('.01','P','Far',b'X')[:3]==(1,1,b'X')
        if not 0<eps<=h or tau>1:
            drive(1,1,7);drive(3,1,7);choice=None
        else:
            assert tau>0
            seq=path0(h,tau,eps)
            measured=None
            for t,a,b in seq[1:]:
                read=drive(t,a,b)
                if t==eps/2:measured=read+noise
            assert measured is not None
            # Both uncertainty sets are public and attached to the directed
            # measured compression. The actuator output is scalar only.
            possible=[m for m,c in (('plus',6-eps),('minus',6+eps))
                      if abs(measured-c)<=eta]
            assert mode in possible
            datum=b'?' if len(possible)>1 else bytes([1+MODES.index(possible[0])])
            heard=rf.send(str(float(tau)),'P','B',datum,rfpath=='lost')
            t,a,b=seq[-1]
            # Test a predeclared guarantee across the admitted modes rather
            # than opportunistic service from favorable measurement errors.
            both=tuple(branch(m,h,t,b,solver) for m in MODES)
            assert all(x is not None for x in both)==(tau<=(1+h)/2)
            if heard[2] in (b'\x01',b'\x02') and eps>eta and all(x is not None for x in both):
                choice=MODES[heard[2][0]-1];knots=both[heard[2][0]-1]
                for s,x,y in knots:
                    if s>t:drive(s,x,y)
            else:
                choice=None;held=b+1-t
                if t<1:drive(1,1,held)
                drive(3,1,held)
        assert any(t==1 and a==1 for t,a,b in trace)
        assert rf.send('3.25','Side','Far',b'G')[:3]==(1,1,b'G')
        return choice,trace[-1],tuple(rf.tape)
    finally:
        p.stdin.close();assert p.wait(timeout=3)==0;p.stdout.close();rf.close()

def main():
    n=0
    for mode,h,eps,delay,eta,rfpath in product(MODES,(F(0),F(1,4),F(1,2)),(F(1,4),F(1,2)),
         (F(1,4),F(5,8),F(11,16)),(F(1,8),F(1,4)),('reach','lost','busy')):
        # Both extremal metrology errors are tested. At eps==eta
        # one extremum gives the shared indistinguishable value 6.
        for noise in (eta,-eta):
            a=assay(mode,h,eps,eta,delay,noise,rfpath,False)
            b=assay(mode,h,eps,eta,delay,noise,rfpath,True)
            assert a==b
            assert bool(a[0])==(eps<=h and eps>eta and eps/2+delay<=(1+h)/2 and rfpath=='reach')
            n+=2
    twin=(F(1,2),F(1,4),F(1,4),F(1,4))
    assert assay('plus',*twin,F(1,4),'reach',False)==assay('minus',*twin,-F(1,4),'reach',False)
    assert assay('plus',*twin,F(1,4),'reach',False)[0] is None
    print(n,'native active-gauge cases with independent suffix solver')
    print('safe relative displacement must exceed read error; measuring and forwarding must finish by the live cut')
    print('same old traverse, route clearance and report survive every refusal in the declared envelope')
if __name__=='__main__':main()
