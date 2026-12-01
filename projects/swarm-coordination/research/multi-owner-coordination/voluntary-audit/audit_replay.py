"""Historical right, physical eligibility and paid inspection are separate."""
from pathlib import Path
from subprocess import Popen,PIPE
from tempfile import TemporaryDirectory
from contextlib import contextmanager
from itertools import product
from fractions import Fraction as F
import sqlite3
import sys

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/"source"))
from radio_io import Radio
from audit_game import qualifies

@contextmanager
def tx(path):
    with sqlite3.connect(path) as c:
        c.execute("begin immediate")
        yield c

def observe(path,elig,comply,scope,blocked,request,local_payment):
    wire=Radio(1)
    p=Popen([str(ROOT/"berth")],stdin=PIPE,stdout=PIPE,text=True)
    def call(a):
        print(a,file=p.stdin,flush=True)
        return p.stdout.readline().strip()
    try:
        assert call("o")=="old"
        if elig: assert call("p")=="prepared"
        old_capture=int(call("v").split()[1])
        assert old_capture==elig
        finished=elig and comply
        if finished: assert call("c")=="c"
        assert call("q")=="closed"
        assert call("v")=="read 0"
        with tx(path) as c:
            c.execute("create table archive (operation integer primary key,crossed int,eligible int)")
            c.execute("insert into archive values(7,?,?)",(finished,old_capture))
            c.execute("create table inspections (operation int primary key,by_role text,old_read int)")
        letter="O" if scope=="operation" else "H"
        ready=wire.send("1.25","P","B",letter.encode(),off=scope=="lost")[2]
        old_dst="A" if blocked else "Private"
        assert wire.send("1.375","Surface2",old_dst,b"M")[2]==b"M"
        write=False; result=None
        if request and not finished and ready==b"H":
            with tx(path) as c:
                got,capable=c.execute("select crossed,eligible from archive where operation=7").fetchone()
                assert got==0
                c.execute("insert into inspections values (7,'H',?)",(capable,))
            write=True
            report=b"R" if capable else b"N"
            r=wire.send("1.75","B","A",report)
            assert r[0]==1
            result=r[2]
            assert result==(None if blocked else report)
        assert wire.send("2.125","Side","C",b"D")[2]==b"D"
        stamp=False
        with tx(path) as c:
            rows=c.execute("select operation,by_role,old_read from inspections").fetchall()
            if write: assert rows==[(7,"H",old_capture)]
            else: assert not rows
            if local_payment: stamp=bool(rows)
            assert c.execute("select crossed,eligible from archive").fetchall()==[(int(finished),old_capture)]
        return int(finished),int(write),result,int(stamp)
    finally:
        p.stdin.close()
        assert p.wait(timeout=3)==0
        p.stdout.close()
        wire.close()

def main():
    n=0
    for elig,comply,scope,blocked,request,local in product((False,True),(False,True),
                          ("historical","operation","lost"),(False,True),(False,True),(False,True)):
        with TemporaryDirectory() as d:
            got=observe(Path(d)/"audit.db",elig,comply,scope,blocked,request,local)
        finished=elig and comply
        audit=not finished and request and scope=="historical"
        assert got==(int(finished),int(audit),
                    (b"R" if elig else b"N") if audit and not blocked else None,
                    int(audit and local))
        n+=1
    print(n,"native cases, original crossing and independent diagnostics preserved")
    # Stated finite source law: unable routes have full receiver A;
    # under the paired refusal intervention the same duty is delivered
    # locally, allowing the audit result to reach A. Both duties count.
    for conf in ("blocked_N","clear_both","blocked_R","lost_scope","remote_fee"):
        scope="lost" if conf=="lost_scope" else "historical"
        local=conf!="remote_fee"
        outputs=[]
        for eligible in (False,True):
            blocked=(conf in ("blocked_N","remote_fee") and not eligible) or (conf=="blocked_R" and eligible)
            with TemporaryDirectory() as d:
                outputs.append(observe(Path(d)/"audit.db",eligible,False,scope,blocked,True,local))
        q_n,q_r,q_a=map(F,(outputs[0][2]==b"N",outputs[1][2]==b"R",outputs[0][3]))
        tested=tuple(qualifies(q_n,q_r,q_a,1,1,3,2,k) for k in ("finding","complete","attempt"))
        expected={"blocked_N":(False,False,True),"clear_both":(False,True,True),
                  "blocked_R":(False,False,False),"lost_scope":(False,False,False),
                  "remote_fee":(False,False,False)}[conf]
        assert tested==expected
        print(conf, q_n,q_r,q_a, tested)
if __name__=="__main__": main()
