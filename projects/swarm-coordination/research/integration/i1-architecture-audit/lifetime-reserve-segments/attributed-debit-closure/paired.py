from pathlib import Path
from itertools import product
from tempfile import TemporaryDirectory
import os,sqlite3,subprocess

ROOT=Path(__file__).resolve().parent
class Pipe:
    def __init__(self,cap):
        self.p=subprocess.Popen([str(ROOT/"native"),str(cap)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    def read(self,cmd):
        print(cmd,file=self.p.stdin,flush=True)
        s=self.p.stdout.readline()
        assert s,(cmd,self.p.poll())
        return s.split()
    def close(self):
        self.p.stdin.close()
        assert self.p.wait(timeout=6)==0
        self.p.stdout.close()

def release(con,observed):
    old=con.execute("select phase,n from hold where id='old'").fetchone()
    assert old==("held",1)
    if observed is None:return "held",0
    assert observed in (0,1)
    nxt="spent" if observed else "recovered"
    with con:
        con.execute("update hold set phase=?,n=? where id='old'",(nxt,observed))
    return nxt,1-observed

def story(order,cap,when,kind):
    with TemporaryDirectory() as td:
        path=Path(td)/"bank"
        c=sqlite3.connect(path)
        with c:
            c.execute("create table hold(id text primary key,phase text,n integer)")
            c.execute("insert into hold values ('old','held',1)")
            c.execute("create table proof(id text primary key,spent integer)")
        c.close()
        r=Pipe(cap)
        # Actual old issue into the broker's volatile native queue; child
        # exits without recording charged status in the separate bank.
        kid=os.fork()
        if kid==0:
            for i,k in enumerate(order):
                assert r.read(f"queue {k} {0.125+i*0.03125} A B 4f 1")==["queued"]
            os._exit(71)
        assert os.waitstatus_to_exitcode(os.waitpid(kid,0)[1])==71
        c=sqlite3.connect(path)
        try:
            assert r.read("total old")==["unqualified"]
            assert r.read("close old")==["closed","old"]
            assert r.read("total old")==(["unqualified"] if "old" in order
                                         else ["total","old","0"])
            early=tuple(r.read("inspect"));assert early==("physical","0","0")
            assert r.read("drain 0.25")==["drained"]
            after=tuple(r.read("inspect"))
            # A further old enqueue must be refused by the fixture closure.
            assert r.read("queue old 0.3125 A B 4f 1")==["refused"]
            def observe():
                if kind=="typed":
                    tag,k,n=r.read("total old");assert (tag,k)==("total","old")
                    return int(n)
                if kind=="direct":
                    tag,n,*w=r.read("archive old");assert tag=="archive" and len(w)==3*int(n)
                    return sum(int(x) for k,_,x in zip(w[::3],w[1::3],w[2::3]) if k=="old")
                # Explicit absence of a qualified same-identity receipt:
                # aggregate state cannot distinguish the alternate old key.
                assert kind=="absent"
                return None
            proof=None
            if when=="early":proof=observe()
            if when=="retained":
                value=observe()
                if value is not None:
                    with c:c.execute("insert into proof values ('old',?)",(value,))
                    assert r.read("ack old")==["retired"]
                    assert r.read("total old")==r.read("archive old")==["retired"]
                c.close();c=sqlite3.connect(path)
            # Separate protected support powers this diagnostic even though
            # it uses the same physical transmitter and prunes old records.
            assert r.read("1.5 A Far 47 0")==["1","1","47","1","1"]
            later=tuple(r.read("inspect"));assert later==("physical","1","1","1.5","1")
            if when=="retained":
                row=c.execute("select spent from proof where id='old'").fetchone()
                proof=row[0] if row else None
            if when=="late":proof=observe()
            assert r.read("close survey")==["closed","survey"]
            observed_survey=r.read("total survey")
            assert observed_survey==["total","survey",str(int("survey" in order[:cap]))]
            phase,available=release(c,proof)
            got=None
            if available:
                got=r.read("2.75 A B 4f 0")
                assert got==["1","1","4f","1","1"]
            true=int("old" in order[:cap])
            assert (proof is None or proof==true)
            assert phase==("held" if kind=="absent" else "spent" if true else "recovered")
            assert true+int(got is not None)<=1
            # At most one native charge was spent from the old reserve.
            return early,after,later,phase,got is not None,proof
        finally:c.close();r.close()

def main():
    orders=((),("old",),("survey",),("old","survey"),("survey","old"))
    n=0
    for cap,o,when in product((1,2),orders,("early","retained","late")):
        a=story(o,cap,when,"typed")
        assert a==story(o,cap,when,"direct")
        assert story(o,cap,when,"absent")[3:] == ("held",False,None)
        n+=3
    for cap in (1,2):
        a,b=(story((k,),cap,"late","typed") for k in ("old","survey"))
        # Same sender/payload/current raw debit and delayed observations.
        assert a[:3]==b[:3] and a[3:]==("spent",False,1) and b[3:]==("recovered",True,0)
        n+=2
    print(n,"real native cases across queue orders, budgets, capture and observer reopens")
    print("identical early and late radio byte observations; named debit controls reuse")
    print("durable old proof allows source retirement without retiring independent survey")
if __name__=="__main__":main()
