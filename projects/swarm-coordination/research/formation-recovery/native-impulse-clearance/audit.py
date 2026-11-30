from fractions import Fraction as F
from itertools import product
from pathlib import Path
import subprocess,sys
T=F(5,16)
D=F(1,4)
M=F(16,5)

def law():
    # Endpoint intervals already separate the two latent velocities before
    # any observation arrives. This is sufficient for the negative claim.
    interval=lambda v:(2*(-D-T*v)/T**2,2*(D-T*v)/T**2)
    inward,outward=interval(F(-1)),interval(F(1))
    assert inward[0]==F(32,25) and outward[1]==-F(32,25)
    assert inward[0]>outward[1]
    assert -M>=outward[0] and M<=inward[1]
    assert T/2 < D and (T/2)/T**2<=M
    assert T-T*T/2>D
    print('Exact continuous bound: first force sets disjoint; informed brake and recovery fit; cap one physically fails')

class Pipe:
    def __init__(self,args):
        self.p=subprocess.Popen(args,stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    def get(self):
        return self.p.stdout.readline().split()
    def cmd(self,text):
        print(text,file=self.p.stdin,flush=True)
        return self.get()
    def close(self):
        self.p.stdin.close()
        assert self.p.wait(timeout=4)==0
        self.p.stdout.close()

def native(plant,radio,imp,queue,naive,actuator,local=False,revoke=False):
    q=Pipe([plant,str(imp),str(actuator),"held" if local else "none"])
    r=Pipe([radio,"6"])
    state=tuple(map(float,q.get()))
    assert state==(1.25,float(imp),1.25,1.25,0.)
    send=lambda t,a,b,p:r.cmd(f"{t} {a} {b} {p.hex()} 0")[:3]
    older=b'o'*queue
    assert send(0.0625,"Side","Base",older)==["1","1",older.hex()]
    # Only the physical plant's owned sensor sees the initial signed speed;
    # the controller receives a sign only via the actual broker callback.
    cue=b"R" if state[1]>0 else b"L"
    got=send(0.125,"P","Base",cue)
    info=got[1]=="1"
    a=(-3.2 if got[2]=="52" else 3.2) if info else naive
    if revoke:
        assert local and q.cmd("revoke")==["revoked"]
        assert q.cmd("auto")==["refused"]
    effective=local and not revoke
    cut=tuple(map(float,q.cmd("auto" if effective else a)))
    safe=lambda row:row[2]>=1.0-1e-6 and row[3]<=1.5+1e-6 and row[4]==0
    first=safe(cut)
    assert send(0.1875,"J","Private",b"diag")==["1","1","64696167"]
    if (info or effective) and actuator==3.2:
        assert first and 1.09<cut[0]<1.41 and abs(cut[1])<1e-5
        t=float(T);h=t/64
        ap=(1.25-cut[0]-(1.5*t-h/2)*cut[1])/(t*t)
        bp=-cut[1]/t-ap
        assert max(abs(ap),abs(bp))<1.7
        leg=tuple(map(float,q.cmd(ap)))
        last=tuple(map(float,q.cmd(bp)))
        assert safe(leg) and safe(last)
        assert abs(last[0]-1.25)<1e-5 and abs(last[1])<1e-5
    q.close();r.close()
    return info,first,got,cut

def delayed(plant,radio,v,delay):
    q=Pipe([plant,str(v),"3.2","none"]);r=Pipe([radio,"6"])
    assert tuple(map(float,q.get()))==(1.25,float(v),1.25,1.25,0.)
    assert r.cmd("0.0625 Side Base 6f6c646572 0")[:3]==["1","1","6f6c646572"]
    def step(a,d):
        x,w,lo,hi,hit=map(float,q.cmd(f"{a}@{d}"))
        assert lo>=1 and hi<=1.5 and not hit
        return x,w
    _,vel=step(0,delay)
    cue="52" if vel>0 else "4c"
    sign=r.cmd(f"{0.125+delay} P Base {cue} 0")[:3]
    assert sign==["1","1",cue]
    a=-3.2 if sign[2]=="52" else 3.2
    x,w=step(a,float(T))
    assert abs(w)<1e-5
    span=(abs(x-1.25)/3.2)**.5
    a=-3.2 if x>1.25 else 3.2
    step(a,span);x,w=step(-a,span)
    assert abs(x-1.25)<1e-5 and abs(w)<1e-5
    assert r.cmd("0.3125 J Private 64696167 0")[:3]==["1","1","64696167"]
    q.close();r.close()
    return delay+float(T)+2*span

def main(plant,radio):
    law()
    for v in (-1,1):
        good=native(plant,radio,v,5,0,3.2)
        assert good[0] and good[1]
        bad=native(plant,radio,v,5,0,1)
        assert bad[0] and not bad[1]
        print(f"impulse {v:+}: actual signed cue enables three-cut recovery; saturated actuator cannot maintain band")
    for action in (-3.2,0,3.2):
        status=[]
        for v in (-1,1):
            info,safe,got,_=native(plant,radio,v,6,action,3.2)
            assert not info and got==["1","0","-"]
            status.append(safe)
        assert not all(status)
        print(f"blind force {action:+}: first-cut support for both impulses {tuple(status)}")
    for v in (-1,1):
        x=native(plant,radio,v,6,0,3.2,local=True)
        assert not x[0] and x[1]
        x=native(plant,radio,v,6,0,3.2,local=True,revoke=True)
        assert not x[0] and not x[1]
    print('Lost cue: local authorized damping recovers both impulses; a revoked grant cannot authorize it')
    print('All 14 model/native comparisons retain the distinct diagnostic')
    assert F(1,4)**2-8*F(1,4)+2>0 and F(9,32)**2-8*F(9,32)+2<0
    for v in (-1,1):
        assert delayed(plant,radio,v,float(T/4))<=3*float(T)
        assert delayed(plant,radio,v,float(T*F(9,32)))>3*float(T)
    print('Exact reveal threshold (4-sqrt(14))*T for joint clearance and restored state; four native near-threshold runs')

if __name__=="__main__":main(*[str(Path(x).resolve()) for x in sys.argv[1:]])
