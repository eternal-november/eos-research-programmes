"""Earlier scoped option, then independently observed physical pad."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import Popen,PIPE,check_output
from itertools import product
import sqlite3,sys
from episode import Cursor,serialized
from contract import compile
from joined import geometry,ExactLocal
from radio_io import Radio

HERE=Path(__file__).resolve().parent

def revise(p,allow):
    with sqlite3.connect(p) as c:
        c.execute("begin immediate")
        epoch,active=c.execute("select epoch,held from local").fetchone()
        assert active==0
        c.execute("update local set epoch=?,granted=?,prior=?",(epoch+1,allow,0))

def snapshot(p):
    with sqlite3.connect(p) as c:return c.execute("select * from local").fetchone()

def acquire(p,epoch,prior):
    with sqlite3.connect(p) as c:
        c.execute("begin immediate")
        got,permitted,earlier,hold=c.execute("select * from local").fetchone()
        if got!=epoch or not permitted or (prior and not earlier) or hold:return False
        c.execute("update local set held=1")
        return True

def run(i,g,expiry,route,busy,cap,rebind,allow,method):
    r=Radio(cap);p=None;actions=[]
    rt=ExactLocal() if method=="direct" else Cursor.load(serialized(i.scope,i.nodes),i.digest)
    def action(c):
        a=rt.action(c);actions.append(a);return a
    with TemporaryDirectory() as td:
        db=Path(td)/"scope"
        with sqlite3.connect(db) as c:
            c.execute("create table local(epoch int,granted int,prior int,held int)")
            c.execute("insert into local values (1,?,1,0)",(allow,))
        try:
            assert action(0)=="offer"
            assert r.send("0.125","Private","A",b"C")[2]==b"C"
            rt.cross(1,("offer",True,expiry))
            assert action(1)=="stage"
            if busy:assert r.send("4.25","Side","Far",b"X")[:3]==(1,1,b"X")
            # Wall has not yet narrowed at 4.375 on the joined clock.
            opt=r.send("4.375","Side","B",b"P")
            early=opt[2]==b"P"
            assert early==bool(not busy or cap>=2)
            if rebind:check_output([sys.executable,"-B",str(HERE/"option.py"),str(db),str(allow)])
            p=Popen([HERE/"cycleplant",str(expiry),str(allow),"0"],text=True,stdin=PIPE,stdout=PIPE)
            print(1,file=p.stdin,flush=True)
            assert p.stdout.readline().strip()=="pad 1"
            epoch,allowed,held_prior,_=snapshot(db)
            valid=bool(early and allowed and held_prior and epoch==1)
            relay=None
            mid,tail=g
            if not valid:
                if mid[1]:
                    relay=r.send("5","Side","J",b"R")[2]
                else:r.send("5","Side","B",b"R",not mid[0])
            # The replacement adapter feeds the original verified first-cut
            # observation only after the local pad and current epoch check.
            rt.cross(2,("pad",True,valid,valid))
            a=action(2);waited=a=="await";swap=False;late=None
            if waited:
                print(99,file=p.stdin,flush=True)
                if relay:late=r.send("5.03125","J","B",relay)[2]
                assert p.stdout.readline().strip()=="later 1" and tail[0]
                if late is None:late=r.send("6","Side","B",b"R")[2]
            else:
                if a=="exchange-now":
                    assert acquire(db,1,True);swap=True
                print(0 if swap else -1,file=p.stdin,flush=True)
            rt.cross(3,("later",waited,bool(late and allowed),bool(late)))
            b=action(3)
            if waited:
                if b=="exchange-late":
                    assert acquire(db,epoch,False);swap=True
                print(1 if swap else -2,file=p.stdin,flush=True)
            else:assert b=="continue"
            final=tuple(map(float,p.stdout.readline().split()))
            p.stdin.close();assert p.wait(timeout=3)==0
            assert final[:2]==(-1,-1) and final[2]>=.99999
            assert final[3:]==(int(swap),int(not swap))
            rt.cross(4,("roles",swap));assert action(4)=="diagnostic"
            assert r.send("14","Side","Far",b"G")[:3]==(1,1,b"G")
            rt.cross(5,("G",True));assert action(5)=="done"
            return actions,tuple(r.tape),final
        finally:
            if p and p.poll() is None:p.kill();p.wait()
            if p:p.stdout.close()
            r.close()

def main():
    i=compile()
    paths={k:geometry(k)[0] for k in ("relay","blocked")}
    n=0
    for life,r,b,c,epoch,allow in product((11,12),paths,range(2),(1,2),range(2),range(2)):
        x=run(i,paths[r],life,r,b,c,epoch,allow,"reuse")
        assert x==run(i,paths[r],life,r,b,c,epoch,allow,"direct")
        want=allow and (life==12 or ((not b or c==2) and not epoch))
        assert x[2][3]==int(want)
        assert x[0][2]==("exchange-now" if allow and (not b or c==2) and not epoch
                         else "await" if life==12 else "retreat")
        n+=2
    print(i.digest)
    print(n,"same-image source replacement/direct traces with early scoped option")
    print("given an actual pad and current scope, a timely option makes eleven sufficient")
    print("a prior paid report or an epoch change can invalidate the option; no earlier physical outage is erased")
if __name__=="__main__":
    if len(sys.argv)>1:revise(sys.argv[1],int(sys.argv[2]))
    else:main()
