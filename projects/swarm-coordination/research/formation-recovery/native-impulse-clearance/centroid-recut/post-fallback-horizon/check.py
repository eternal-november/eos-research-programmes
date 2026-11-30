from fractions import Fraction as F
import subprocess,sys
T=F(5,16);E=F(7,50)
s=F(5,4)+T/4
tau=2*(F(1,16)-T/8+E)
a=2*(1-s+tau/2)/tau**2
assert tau==F(523,1600) and -F(24,5)<a<0
# At this continuous extremal path toward contact the relative range is
# monotone and c is monotone to -E, since absolute unactuated speed is 1/2.
assert -2< -F(1,2)+a*tau<0
assert -E< -3*T/16<0
print("Exact continuous support-loss horizon: 523/1600 after the second cut; closed-band path attains it")
for sign in (-1,1):
    nodes=[]
    for perturb in (-.01,.01):
        p=subprocess.Popen([sys.argv[1],str(sign)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        p.stdout.readline()
        def cmd(m,u,d=None):
            print(f"{m} {u}" if d is None else f"{m} {u}@{d}",file=p.stdin,flush=True)
            return tuple(map(float,p.stdout.readline().split()))
        cmd("both",-sign*3.2)
        r,v,c,w,*_=cmd("heavy",-sign*1.575)
        X=c+r/4;V=w+v/4
        want=1 if V<0 else 1.5
        lim=(want/4+(-float(E) if V<0 else float(E))-X)/V
        d=lim+perturb
        assert .32<lim<.35
        # Keep small geometric room in the shorter native replay.
        end=want+sign*.01
        a=2*(end-r-v*d)/(d*(d+d/128))
        out=[cmd("light",a,d/2),cmd("light",a,d/2)]
        p.stdin.close();assert p.wait(timeout=4)==0;p.stdout.close()
        good=all(x[4]>1 and x[5]<1.5 and x[6]<float(E) and x[7]==0 for x in out)
        assert good==(perturb<0)
        nodes.append(good)
    print(f"impulse {sign:+}: below and above native projection bound {tuple(nodes)}")

def rescue(plant,radio,sign,delay,queue):
    p=subprocess.Popen([plant,str(sign)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    q=subprocess.Popen([radio,"6"],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    def qsend(t,a,b,payload):
        print(f"{t} {a} {b} {payload.hex()} 0",file=q.stdin,flush=True)
        return q.stdout.readline().split()[:3]
    assert qsend(.0625,"Side","Far",b'o'*queue)[:2]==["1","1"]
    def cmd(m,u,d=None):
        print(f"{m} {u}" if d is None else f"{m} {u}@{d}",file=p.stdin,flush=True)
        return tuple(map(float,p.stdout.readline().split()))
    p.stdout.readline()
    cmd("both",-sign*3.2)
    cmd("heavy",-sign*1.575)
    r,v,c,w,*_=cmd("light",0,delay)
    B=c+r/4;V=w+v/4
    assert abs(V)>.49
    pulse=qsend(.125+delay,"P","Far",b"H")
    granted=pulse[1]=="1"
    good=None
    if granted:
        dur=abs(V)/1.6
        st=cmd("heavy",1.6*(1 if V<0 else -1),dur)
        good=st[4]>1 and st[5]<1.5 and st[6]<float(E) and st[7]==0
        # Ideal necessary condition for any braking of B before its
        # projected occupancy interval ends, given the entire force cap.
        X_stop=B+(V*abs(V))/(2*1.6)
        margin=(X_stop-(1/4-float(E))) if V<0 else (float(E)+3/8-X_stop)
        if delay>.1: assert margin<-.005 and not good
        else: assert margin>.005 and good
        assert abs(st[1])<1e-5 and abs(st[3])<1e-5
    assert qsend(.5,"J","Private",b"diag")==["1","1","64696167"]
    p.stdin.close();q.stdin.close()
    assert p.wait(timeout=4)==q.wait(timeout=4)==0
    p.stdout.close();q.stdout.close()
    return granted,good

for sign in (-1,1):
    assert rescue(sys.argv[1],sys.argv[2],sign,.05,5)==(True,True)
    assert rescue(sys.argv[1],sys.argv[2],sign,.05,6)==(False,None)
    assert rescue(sys.argv[1],sys.argv[2],sign,.20,5)==(True,False)
print("Six permission/rescue controls: only early delivered authority stabilizes both invariants; separate diagnostic retained")
