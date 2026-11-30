"""A fresh receipt query needs a longer physically available hold and the actual radio budget."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import Popen,PIPE
from itertools import product
import sqlite3
from radio_io import Radio
from mobile import BORDER,LEG,ACK
D=Path(__file__).resolve().parent

def choose(now,e,d,cap,verified,direct):
    # The matched direct policy enumerates which of the two optional
    # consecutive windows can fit before both independent deadlines.
    if verified:return False
    if direct:
        queries=[(q,r) for q,r in ((16,32),) if now+r<=d and now+r+LEG<=e and cap>=2]
        return bool(queries)
    return now+32<=d and now+32+LEG<=e and cap>=2

def run(space,report,cap,loss,direct=False,force=False):
    a=64;target=a+LEG;now=target+ACK
    e=now+LEG+space; d=now+report
    r=Radio(cap);p=Popen([D/"plant",str(a),str(e),"1"],text=True,stdin=PIPE,stdout=PIPE)
    with TemporaryDirectory() as t:
        journal=Path(t)/"sink"
        with sqlite3.connect(journal) as c:c.execute("create table held(id text primary key,value text)")
        try:
            assert p.stdout.readline().split()[0]=="pickup"
            assert r.send(".125","A","J",b"Q")[:3]==(1,1,b"Q")
            assert p.stdout.readline().strip()=="cut 0.25 0"
            print(1,file=p.stdin,flush=True)
            assert p.stdout.readline().strip()=="target 2.5"
            data=r.send(str(target/256),"J","B",b"Q",loss=="data")
            if data[2]:
                with sqlite3.connect(journal) as c:c.execute("insert into held values('report:Q','K')")
            assert p.stdout.readline().strip()=="ack 2.5"
            known=False
            if data[2]:known=r.send(str(now/256),"B","J",b"K",loss=="ack")[2]==b"K"
            query=choose(now,e,d,cap,known,direct) or force
            print(2 if query else 1,file=p.stdin,flush=True)
            resulting=None
            if query:
                assert p.stdout.readline().strip()=="poll 2.5"
                demand=r.send(str((now+16)/256),"J","B",b"?")
                assert p.stdout.readline().strip()=="receipt 2.5"
                if demand[2]:
                    with sqlite3.connect(journal) as c:answer=c.execute("select value from held where id='report:Q'").fetchone()
                    got=r.send(str((now+32)/256),"B","J",answer[0].encode() if answer else b"N")
                    resulting=got[2]
                    known=known or resulting==b"K" and now+32<=d
            label,loss_support,x,_=p.stdout.readline().split()
            assert label=="finish" and float(x)==.25
            p.stdin.close();assert p.wait(timeout=3)==0
            assert r.send("7.25","Side","Far",b"G")[:3]==(1,1,b"G")
            with sqlite3.connect(journal) as c:count=c.execute("select count(*) from held").fetchone()[0]
            assert count==int(loss!="data")
            return query,known,int(loss_support),resulting,count,tuple(r.tape)
        finally:
            if p.poll() is None:p.kill();p.wait()
            p.stdout.close();r.close()
def main():
    n=0
    for e,d,c,loss in product((31,32),(31,32),(1,2),("none","ack","data")):
        r=run(e,d,c,loss)
        assert r==run(e,d,c,loss,True); n+=2
        allow=loss!="none" and e==d==32 and c==2
        assert r[:4]==(allow,loss=="none" or allow and loss=="ack",-1,
                        (b"K" if loss=="ack" else b"N") if allow else None)
    x=run(31,32,2,"ack",force=True)
    assert x[0] and x[1] and x[2]>=0
    x=run(32,32,1,"ack",force=True)
    assert x[:4]==(True,False,-1,None)
    print(n,"same-information native receipt recovery controls")
    print("query can return exact paid result or explicit pending; it does not replay the report")
    print("one missing hold tick or one occupied native byte changes whether retry is allowed")
if __name__=="__main__":main()
