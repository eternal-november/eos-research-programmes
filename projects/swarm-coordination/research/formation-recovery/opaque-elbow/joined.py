from math import sqrt,atan2,pi,sin,cos,floor,ceil
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import Popen,PIPE,check_output
import sqlite3,sys
from itertools import product
from radio_io import Radio

HERE=Path(__file__).resolve().parent
N=4096
T=sqrt(2)
H=.3
s=H+sqrt(H*H+1)
side=(s-sqrt(2-s*s))/2
RELEASE=ceil(N*(T-side)/T)
LOSS=floor(N*side/T)+1

def scope(path,cmd,*args):
    with sqlite3.connect(path) as c:
        c.execute("begin immediate")
        if cmd=="new":
            c.execute("create table gate(epoch int,owed int,deadline int,applied int)")
            c.execute("insert into gate values (1,1,?,-1)",args)
        elif cmd=="retire":
            c.execute("update gate set epoch=epoch+1,owed=0")
        else:raise ValueError(cmd)

def authorize(path,i,epoch,qualified,forced):
    with sqlite3.connect(path) as c:
        c.execute("begin immediate")
        v,owed,d,applied=c.execute("select * from gate").fetchone()
        if v!=epoch or not owed or i>d or applied>=0 or not (qualified or forced):return False
        c.execute("update gate set applied=?,owed=0",(i,))
        return True

def worst(a,b,direct):
    if not direct:return T/4 if a>=b else a*b/(a+b)
    # Independently optimize the whole remaining normalized angle envelope.
    theta=atan2(b,a)
    q=max(theta,pi/4)
    return cos(q)*sin(q)/(cos(q)+sin(q))

def run(request,deadline,mode,deploy,direct=False,allowance=.05):
    events=sorted({request,deadline,2048,512,3584,RELEASE-1,RELEASE,*([deploy] if deploy<=N else [])})
    p=Popen([HERE/"plant",str(deploy),*map(str,events)],text=True,stdin=PIPE,stdout=PIPE)
    radio=Radio(6)
    with TemporaryDirectory() as t:
        db=Path(t)/"wall";scope(db,"new",deadline)
        applied=-1; samples=[]
        try:
            for j in events:
                i,a,b,relay=map(float,p.stdout.readline().split())
                assert i==j and relay in (0,1)
                if i==RELEASE and mode=="withdraw":
                    check_output([sys.executable,"-B",str(HERE/"joined.py"),str(db),"retire"])
                if request<=i<=deadline:
                    if authorize(db,j,1,bool(relay) or worst(a,b,direct)<=H,mode=="forced" and i==request):
                        applied=j;yes=1
                    else:yes=0
                else:yes=0
                print(yes,file=p.stdin,flush=True)
                if i==2048:
                    visible=a*b/(a+b)<=(H if applied>=0 else .375)
                    if relay and not visible:
                        slot=2048*T/N
                        q=radio.send(str(slot),"A","J",b"R")
                        assert q[:3]==(1,1,b"R")
                        arrived=slot+1/32
                        z=radio.send(str(arrived),"J","B",q[2])
                    else:
                        slot=2048*T/N;arrived=slot
                        z=radio.send(str(arrived),"A","B",b"R",not visible)
                    samples.append((z[2]==b"R",z[2]==b"R" and arrived<=slot+allowance))
            f=tuple(map(float,p.stdout.readline().split()))
            p.stdin.close();assert p.wait(timeout=3)==0
            assert f[0]==applied and abs(f[2]-1)<1e-6 and f[3]<1.00001
            assert radio.send("1.625","Side","Far",b"G")[:3]==(1,1,b"G")
            with sqlite3.connect(db) as c:still=c.execute("select owed from gate").fetchone()[0]
            return (f,tuple(samples),tuple(radio.tape),still)
        finally:
            if p.poll() is None:p.kill();p.wait(timeout=3)
            p.stdout.close();radio.close()

def main():
    n=0
    # Both mirrored observations have the same current ray and clearance.
    # The early arm cannot certify the remainder until RELEASE.
    for request,deadline,mode,deploy,wanted,first_loss,report,owed in (
       (512,4096,"guard",9999,RELEASE,-1,True,0),
       (3584,4096,"guard",9999,3584,-1,True,0),
       (512,RELEASE-1,"guard",9999,-1,-1,True,1),
       (512,4096,"withdraw",9999,-1,-1,True,0),
       (512,4096,"forced",9999,512,LOSS,False,0),
       (512,4096,"forced",LOSS-1,512,-1,True,0),
       (512,4096,"forced",LOSS+1,512,LOSS,True,0),
       (512,4096,"guard",600,600,-1,True,0)):
        q=run(request,deadline,mode,deploy)
        assert q==run(request,deadline,mode,deploy,True);n+=2
        f,r,wire,remain=q
        assert (f[0],f[1],r,remain)==(wanted,first_loss,((report,report),),owed),(q,(wanted,first_loss,((report,report),),owed))
    tight=run(512,4096,"forced",LOSS-1,allowance=1/64)
    assert tight==run(512,4096,"forced",LOSS-1,True,allowance=1/64)
    assert tight[0][1]==-1 and tight[1]==((True,False),)
    n+=2
    print(n,"native exact-direct wall and relay controls")
    print("first safe closure cut",RELEASE,"first forced direct outage cut",LOSS)
    print("early relay preserves continuous path; late relay restores service but not prior continuity")
    print("the connected two-hop path can still miss the separate report deadline")
if __name__=="__main__":
    if len(sys.argv)>1:scope(*sys.argv[1:])
    else:main()
