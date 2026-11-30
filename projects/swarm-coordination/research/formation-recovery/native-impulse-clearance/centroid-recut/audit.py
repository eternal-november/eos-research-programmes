from fractions import Fraction as F
from pathlib import Path
from itertools import product
import sqlite3,subprocess,sys,tempfile
from recut import select

T=5/16; h=T/64
K=T*(T+h)/2
MARGIN=1e-4
FORCE={"both":3.2,"light":4.8,"heavy":1.6}
COUPLE={"both":0.,"light":-.25,"heavy":.75}
class Pipe:
    def __init__(self,args):
        self.p=subprocess.Popen(args,stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    def get(self):
        return self.p.stdout.readline().split()
    def cmd(self,s):
        print(s,file=self.p.stdin,flush=True);return self.get()
    def close(self):
        self.p.stdin.close();assert self.p.wait(timeout=4)==0;self.p.stdout.close()

def choose_rest(source,actuator,E):
    r,v,c,w,*_=source
    assert abs(v)<1e-5 and abs(w)<1e-5
    delta=1.25-r
    a_lim=FORCE[actuator]
    k=abs(COUPLE[actuator])
    dis=min(abs(delta),a_lim*T*T,(E-abs(c)-MARGIN)/k if k else float("inf"))
    assert dis>=0
    a=dis/T**2*(1 if delta>=0 else -1)
    return a

def end_interval(source,actuator,E):
    r,v,c,w,*_=source
    lower,upper=-FORCE[actuator],FORCE[actuator]
    for j in range(1,65):
        d=j*h;q=h*h*j*(j+1)/2
        for center,k,left,right in ((r+v*d,q,1+MARGIN,1.5-MARGIN),
                (c+w*d,COUPLE[actuator]*q,-E+MARGIN,E-MARGIN)):
            if not k:
                assert left<=center<=right;continue
            a,b=sorted(((left-center)/k,(right-center)/k))
            lower=max(lower,a);upper=min(upper,b)
    return lower,upper

def guarded_end(source,actuator,E):
    r,v,c,w,*_=source
    low,high=end_interval(source,actuator,E)
    assert low<=high # admitted test scope, not a promise after arbitrary faults
    stop=-v/T
    if low<=stop<=high:return stop,True
    desired=(1.25-r-v*T)/K
    return max(low,min(high,desired)),False

def native(plant,radio,sign,initial,after,E0,grant_load):
    q=Pipe([plant,str(sign)]);n=Pipe([radio,"6"])
    h0=tuple(map(float,q.get()));assert h0[:4]==(1.25,float(sign),0.,0.)
    def pkt(t,a,b,p):return n.cmd(f"{t} {a} {b} {p.hex()} 0")[:3]
    assert pkt(.0625,"Side","Base",b"prior")==["1","1","7072696f72"]
    cue=b"R" if h0[1]>0 else b"L"
    sign_notice=pkt(.125,"P","Base",cue)
    assert '1'==sign_notice[1]
    def step(mode,a):
        return tuple(map(float,q.cmd(f"{mode} {a:.12g}")))
    first=step("both",-3.2 if sign_notice[2]=="52" else 3.2)
    E=E0
    with tempfile.TemporaryDirectory() as d:
        o=Path(d)
        with sqlite3.connect(o/"actuator.db") as ac, sqlite3.connect(o/"writer.db") as wr:
            ac.execute("CREATE TABLE support(stamp PRIMARY KEY,actuator)")
            ac.execute("INSERT INTO support VALUES(1,?)",(initial,));ac.commit()
            wr.executescript("CREATE TABLE grant(stamp PRIMARY KEY,width); CREATE TABLE journal(leg PRIMARY KEY,stamp,action); CREATE TABLE duty(task PRIMARY KEY,status);")
            wr.execute("INSERT INTO grant VALUES(1,?)",(E,))
            if grant_load:
                old=b"q"*grant_load
                assert pkt(.1875,"A","Far",old)==["1","1",old.hex()]
                issued=pkt(.25,"P","Far",b"G")
                assert issued[0]=="1"
                if issued[1]=="1":
                    assert issued[2]=="47"
                    wr.execute("INSERT INTO grant VALUES(2,.12)")
            wr.commit()
            def port():
                return (ac.execute("SELECT * FROM support ORDER BY stamp DESC LIMIT 1").fetchone(),
                        wr.execute("SELECT * FROM grant ORDER BY stamp DESC LIMIT 1").fetchone())
            (generation,eligible),(_,E)=port()
            a=choose_rest(first,eligible,E)
            middle=step(eligible,a)
            wr.execute("INSERT INTO journal VALUES(1,?,?)",(generation,a));wr.commit()
            if after!=initial:
                ac.execute("INSERT INTO support VALUES(2,?)",(after,));ac.commit()
            (generation,eligible),(_,E)=port()
            direct,stop=guarded_end(middle,eligible,E)
            bounds=end_interval(middle,eligible,E)
            chosen=select(middle,eligible,E,bounds,COUPLE[eligible],T,h,generation)
            assert chosen is not None
            b,grade,cursor=chosen
            # Compare with an ordinary same-input direct safe projection.
            assert abs(direct-b)<1e-9
            last=step(eligible,b)
            wr.execute("INSERT INTO journal VALUES(2,?,?)",(generation,b));wr.commit()
            for actual in (first,middle,last):
                assert actual[4]>1 and actual[5]<1.5 and actual[6]<E and actual[7]==0
            full=abs(last[0]-1.25)<1e-5 and abs(last[1])<1e-5
            assert (abs(last[1])<1e-5)==stop
            actual_grade="full" if full else "rest" if stop else "bounded"
            cursor.cross(1,("qualified",actual_grade))
            assert cursor.action(1)=="done" and grade==actual_grade
            assert pkt(.3125,"J","Private",b"diag")==["1","1","64696167"]
            wr.execute("INSERT INTO duty VALUES('diagnostic','done')")
            wr.execute("INSERT INTO duty VALUES('restore',?)",("done" if full else "owed",));wr.commit()
            assert wr.execute("SELECT status FROM duty WHERE task='diagnostic'").fetchone()==("done",)
        ac.close();wr.close()
    q.close(); n.close()
    return full,stop,last[6],abs(last[0]-1.25)

def swept_counterexample(plant):
    p=Pipe([plant,"1"])
    assert float(p.get()[0])==1.25
    start=tuple(map(float,p.cmd("both -1.6")))
    low,high=end_interval(start,"both",.05)
    assert low>high and select(start,"both",.05,(low,high),0.,T,h,1) is None
    end=tuple(map(float,p.cmd("both -3.2")))
    p.close()
    assert 1<start[0]<1.5 and 1<end[0]<1.5 and end[5]>1.51
    assert end[7]==0 and end[6]<1e-5
    print("Swept native control: safe endpoints and zero centroid drift conceal a range breach")

def main(plant,radio):
    T=F(5,16)
    E=F(1,20)
    desire=T*F(63,64)/2
    assert desire<F(8,5)*T*T and desire/4<E<3*desire/4
    assert F(315,8192)==desire/4
    assert F(7,50)>3*desire/4 and F(7,50)<F(5,4)*desire
    print("Exact rest/switch witnesses distinguish balanced, light-only and heavy-only centroid support")
    for v in (-1,1):
        assert native(plant,radio,v,"light","light",.05,0)[:2]==(True,True)
        low=native(plant,radio,v,"heavy","heavy",.05,6)
        assert low[:2]==(False,True) and .086<low[3]<.089
        assert native(plant,radio,v,"heavy","heavy",.05,5)[:2]==(True,True)
        assert native(plant,radio,v,"light","heavy",.14,0)[:2]==(True,True)
        alt=native(plant,radio,v,"heavy","light",.14,0)
        assert alt[:2]==(False,False) and .139<alt[2]<.14
        print(f"impulse {v:+}: heavy partial residual {low[3]:.5f}; reverse handoff safely withholds restored velocity")
    print("Ten installed common-cursor paths match the direct guard; original strip, current centroid and separate diagnostic preserved")
    swept_counterexample(plant)
if __name__=="__main__":main(*[str(Path(x).resolve()) for x in sys.argv[1:]])
