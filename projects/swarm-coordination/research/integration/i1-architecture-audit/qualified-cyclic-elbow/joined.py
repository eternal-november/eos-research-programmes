from pathlib import Path
from subprocess import Popen,PIPE
from tempfile import TemporaryDirectory
from math import sqrt
import sqlite3
from episode import Cursor,serialized
from contract import ROOT,compile
from radio_io import Radio

HERE=Path(__file__).resolve().parent

def geometry(route):
    # Elbow midpoint coincides with the support plant's first pad cut.
    # After one support-unit wait the two elbow carriers are on its
    # settled right side; no later special geometry is added.
    relay=1309 if route=="relay" else 9999
    proc=Popen([HERE/"elbow",str(relay),"512","2048","4096"],text=True,stdin=PIPE,stdout=PIPE)
    result=[]
    for i in (512,2048,4096):
        t,a,b,r=map(float,proc.stdout.readline().split());assert t==i
        if i==512:print(int(route!="direct"),file=proc.stdin,flush=True)
        else:
            result.append((a*b/(a+b)<=(.375 if route=="direct" else .3),bool(r)))
            print(0,file=proc.stdin,flush=True)
    wall,loss,clearance,reach,_=map(float,proc.stdout.readline().split())
    proc.stdin.close();assert proc.wait(timeout=3)==0;proc.stdout.close()
    assert abs(clearance-1)<1e-6 and reach<1.00001
    assert (loss<0)==(route!="blocked")
    return tuple(result),int(loss)

def current(db):
    with sqlite3.connect(db) as c:return bool(c.execute("select allowed from scope").fetchone()[0])

def lock(db,delivered,deadline,k):
    with sqlite3.connect(db) as c:
        c.execute("begin immediate")
        assert c.execute("select allowed,held from scope").fetchone()==(1,0)
        assert delivered and 11+k<=deadline
        c.execute("update scope set held=1")

class ExactLocal:
    """Independent decision algorithm on precisely the runtime receipt tape."""
    def __init__(self):self.o=None;self.p=None;self.l=None
    def action(self,n):
        if n==0:return "offer"
        if n==1:return "stage" if self.o[1] and self.o[2]>=10 else "stay"
        if n==2:
            if not self.p[1]:return "stay"
            if self.p[2] and self.o[2]>=11:return "exchange-now"
            possible_late = not self.p[3] # raw direct plus current refusal leaves no participating variant
            if self.o[2]>=12 and possible_late:return "await"
            return "retreat"
        if n==3:
            if not self.l[1]:return "continue"
            return "exchange-late" if self.l[2] else "retreat-late"
        return "diagnostic" if n==4 else "done"
    def cross(self,n,receipt):
        if n==1:self.o=receipt
        if n==2:self.p=receipt
        if n==3:self.l=receipt

def trial(root,img,geom,method):
    rt=ExactLocal() if method=="reference" else Cursor.load(serialized(img.scope,img.nodes),img.digest)
    r=Radio(6);p=None;seq=[]
    def action(i):
        a=rt.action(i);seq.append((i,a));return a
    def cross(i,x):
        seq.append((i,x));rt.cross(i,x)
    with TemporaryDirectory() as tmp:
        db=Path(tmp)/"offdock"
        with sqlite3.connect(db) as c:
            c.execute("create table scope(allowed int,held int)")
            c.execute("insert into scope values (?,0)",(root.grant,))
        try:
            assert action(0)=="offer"
            packet=r.send("0.125","Private","A",b"C",not root.offered)
            assert packet[0]==1
            offered=packet[2]==b"C"
            cross(1,("offer",offered,root.expiry if offered else 0))
            first=action(1)
            prep=first=="stage"
            p=Popen([HERE/"cycleplant",str(root.expiry),str(int(root.grant)),"0"],
                    text=True,stdin=PIPE,stdout=PIPE)
            print(int(prep),file=p.stdin,flush=True)
            assert p.stdout.readline().strip()==("pad 1" if prep else "pad 0")
            mid,tail=geom[0];relay=None;immediate=False
            if prep:
                if mid[1] and not mid[0]:
                    relay=r.send("5","Side","J",b"R")[2]
                    assert relay==b"R"
                else:immediate=r.send("5","Side","B",b"R",not mid[0])[2]==b"R"
            cross(2,("pad",prep,immediate and current(db),immediate))
            next=action(2)
            waited=next=="await"
            swapped=False
            late=False
            if waited:
                print(99,file=p.stdin,flush=True)
                if relay is not None:late=r.send("5.03125","J","B",relay)[2]==b"R"
                assert p.stdout.readline().strip()=="later 1"
                if relay is None and root.late:
                    assert tail[0]
                    late=r.send("6","Side","B",b"R")[2]==b"R"
            else:
                if next=="exchange-now":
                    lock(db,immediate,root.expiry,0);swapped=True
                print(0 if swapped else -1,file=p.stdin,flush=True)
            cross(3,("later",waited,late and current(db),late))
            a=action(3)
            if waited:
                if a=="exchange-late":
                    lock(db,late,root.expiry,1);swapped=True
                print(1 if swapped else -2,file=p.stdin,flush=True)
            else:assert a=="continue"
            final=tuple(map(float,p.stdout.readline().strip().split()))
            p.stdin.close();assert p.wait(timeout=3)==0
            assert final[:2]==(-1,-1) and final[2]>=.99999
            assert final[3:]==(int(swapped),int(not swapped))
            cross(4,("roles",swapped))
            assert action(4)=="diagnostic"
            diag=r.send("14","Side","Far",b"G")
            assert diag[:3]==(1,1,b"G")
            cross(5,("G",True));assert action(5)=="done"
            return seq,tuple(r.tape),final
        finally:
            if p and p.poll() is None:p.kill();p.wait()
            if p:p.stdout.close()
            r.close()

def main():
    i=compile()
    g={u:geometry(u) for u in ("direct","relay","blocked")}
    assert g["blocked"][1]==1310; assert g["relay"][1]==-1
    count=0
    for w in ROOT:
        a=trial(w,i,g[w.route],"compiled")
        assert a==trial(w,i,g[w.route],"reference");count+=2
        expect=w.offered and w.grant and (w.expiry>=11 if w.route=="direct" else
                  w.expiry>=12 and (w.route=="relay" or w.late))
        assert a[-1][3]==int(expect)
    print(len(i.nodes),"compiled nodes;",count,"joined native / exact direct traces")
    print("qualified local arrival at five can settle by eleven; relay or late reissue requires twelve")
    print("safe retreat and independent diagnostic survive when the added exchange remains owed")
if __name__=="__main__":main()
