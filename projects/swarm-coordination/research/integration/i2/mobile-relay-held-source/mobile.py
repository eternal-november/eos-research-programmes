"""Actual store-carry-forward report while keeping a live source station."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import Popen,PIPE,check_output
import sqlite3,sys
from radio_io import Radio

HERE=Path(__file__).resolve().parent
BORDER=64
LEG=576
ACK=32

def issue(db,enabled,ended):
    with sqlite3.connect(db) as c:
        c.execute("begin immediate")
        assert not c.execute("select count(*) from holds").fetchone()[0]
        c.execute("insert into holds values (?,?)",(int(enabled),int(ended)))

def hold(db,start,expiry,arrived):
    with sqlite3.connect(db) as c:
        c.execute("begin immediate")
        if not arrived or c.execute("select enabled,expires from holds").fetchone()!=(1,expiry):return False
        if start+2*LEG+ACK>expiry:return False
        c.execute("insert into dispatched values (?)",(start,))
        return True

def choose(a,enabled,expiry,report_deadline,custody,direct):
    if not (enabled and custody):return None
    if direct:
        starts=[s for s in range(max(a,BORDER),expiry+1) if
                s+LEG+ACK<=report_deadline and s+2*LEG+ACK<=expiry]
        return min(starts,default=None)
    s=max(a,BORDER)
    return s if s+LEG+ACK<=report_deadline and s+2*LEG+ACK<=expiry else None

def run(a,e,d,enabled,loss,direct=False,force=False):
    p=Popen([HERE/"plant",str(a),str(e),str(int(enabled))],text=True,stdin=PIPE,stdout=PIPE)
    r=Radio(6)
    with TemporaryDirectory() as t:
        db=Path(t)/"owners"
        with sqlite3.connect(db) as c:
            c.executescript("create table holds(enabled int,expires int);create table dispatched(at int);"
                            "create table sink(id text primary key,body text);")
        try:
            name,x=p.stdout.readline().split()
            assert name=="pickup" and float(x)<=.5
            source=r.send(".125","A","J",b"Q",loss=="pickup")
            have=source[2]==b"Q"
            assert source[0]==1
            name,x,y=p.stdout.readline().split()
            assert name=="cut" and float(x)==.25
            arrived=float(y)==0.
            check_output([sys.executable,"-B",str(HERE/"mobile.py"),str(db),str(int(enabled)),str(e)])
            s=choose(a,enabled,e,d,have,direct)
            if force:s=max(a,BORDER)
            if s is not None and not force:assert hold(db,s,e,arrived)
            print(int(s is not None),file=p.stdin,flush=True)
            physical=False;settled=False
            if s is not None:
                name,x=p.stdout.readline().split()
                assert name=="target" and float(x)==2.5
                y=r.send(str((s+LEG)/256),"J","B",source[2],loss=="data")
                assert y[0]==1
                if y[2]==b"Q":
                    with sqlite3.connect(db) as c:c.execute("insert into sink values('report:Q','Q')")
                    physical=True
                name,x=p.stdout.readline().split()
                assert name=="ack" and float(x)==2.5
                if physical:
                    v=r.send(str((s+LEG+ACK)/256),"B","J",b"K",loss=="ack")
                    assert v[0]==1
                    settled=v[2]==b"K" and s+LEG+ACK<=d
                print(1,file=p.stdin,flush=True)
            label,v,x,distance=p.stdout.readline().split()
            assert label=="finish" and float(x)==.25 and float(distance)>=.249999
            p.stdin.close();assert p.wait(timeout=3)==0
            assert r.send("7.25","Side","Far",b"G")[:3]==(1,1,b"G")
            return s,physical,settled,int(v),tuple(r.tape)
        finally:
            if p.poll() is None:p.kill();p.wait()
            p.stdout.close();r.close()

def main():
    n=0
    for a,ed,dd,permitted,loss in product((64,192),(-1,0),(-1,0),(False,True),("none","pickup","data","ack")):
        s=max(a,BORDER);E=s+2*LEG+ACK+ed;D=s+LEG+ACK+dd
        x=run(a,E,D,permitted,loss)
        assert x==run(a,E,D,permitted,loss,True)
        go=permitted and ed==0 and dd==0 and loss!="pickup"
        assert (x[0] is not None)==go and x[3]==-1
        assert x[1]==(go and loss!="data")
        assert x[2]==(go and loss=="none")
        n+=2
    forced=run(64,64+2*LEG+ACK-1,64+LEG+ACK,False,"none",force=True)
    assert forced[1:3]==(True,True) and forced[3]>=0
    print(n,"native custody, independent authority and same-information elapsed-time controls")
    print("actual delivery may lack a receipt; separate old support and diagnostic are never credited by that alone")
    print("without qualified substitute the opposed requirements have no lawful first departure")
if __name__=="__main__":
    if len(sys.argv)>1:issue(*sys.argv[1:])
    else:main()
