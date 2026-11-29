"""Durable source, snapshot aggregate receiver, and typed actual effect ledger."""
import sqlite3
from contextlib import closing
import os,sys,json
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from index import Index,DirectTree

SCHEMA="""
create table Current(groupid int primary key, sid text not null, epoch int not null);
create table Certificate(sid text, epoch int, lo int, hi int, primary key(sid,epoch));
create table Duty(job int primary key, groupid int, cut int, paid text);
create table Publication(seq integer primary key, event text);
create table Delta(seq integer primary key autoincrement, job int not null);
create table Floor(seq int not null);
insert into Floor values (0);
"""
def connect(p):
    db=sqlite3.connect(p,isolation_level=None)
    db.execute("pragma synchronous=full")
    return db

def publish(p,op,args,fail):
    with closing(connect(p)) as d:
        d.execute("begin immediate")
        if op=="bind":
            group,sid,k=args
            assert d.execute("select epoch from Current where groupid=?",(group,)).fetchone()[0]<k
            d.execute("update Current set sid=?,epoch=? where groupid=?",(sid,k,group))
        elif op=="offer":
            sid,k,lo,hi=args
            assert lo<hi
            d.execute("insert into Certificate values(?,?,?,?)",(sid,k,lo,hi))
        elif op=="reclaim":
            floor,=args
            d.execute("update Floor set seq=? where seq<=?",(floor,floor))
            d.execute("delete from Delta where seq<=?",(floor,))
        elif op=="settle":
            key,sid,k,cut,payload=args
            witness=d.execute("select D.cut,D.paid,C.sid,C.epoch,F.lo,F.hi from Duty D "
                     "join Current C using(groupid) left join Certificate F "
                     "on C.sid=F.sid and C.epoch=F.epoch where D.job=?",(key,)).fetchone()
            if witness[1] is None:
                scheduled,_,actual_s,actual_k,lo,hi=witness
                assert (sid,k)==(actual_s,actual_k) and cut==scheduled and lo<=cut<hi
                d.execute("update Duty set paid=? where job=?",(payload,key))
                if d.execute("select groupid from Duty where job=?",(key,)).fetchone()[0]==0:
                    d.execute("insert into Delta(job) values(?)",(key,))
            else:
                assert witness[1]==payload
        else:
            raise AssertionError(op)
        d.execute("insert into Publication(event) values(?)",(op,))
        if fail=="before":os._exit(51)
        d.commit()
        if fail=="after":os._exit(52)

def called(db,op,*args,fail="no"):
    out=run([sys.executable,"-B",__file__,"child",str(db),op,json.dumps(args),fail],
            capture_output=True,text=True)
    assert out.returncode=={"no":0,"before":51,"after":52}[fail],out.stderr
class Cache:
    def __init__(self,rows):
        self.ind=Index(rows)
        self.ref=DirectTree(rows)
        self.cursor=0
        self.effects=0
        self.rebuilds=0
    def pull(self,d):
        floor,=d.execute("select seq from Floor").fetchone()
        if self.cursor<floor:
            # No old delta suffix can justify the local active bitset.
            # This rebuild charges reading all source rows and uses the
            # same snapshot as the subsequent selector/certificate reads.
            rows=d.execute("select job,cut,paid from Duty where groupid=0").fetchall()
            gen=[(j,t) for j,t,_ in rows]
            self.ind,self.ref=Index(gen),DirectTree(gen)
            for j,t,v in rows:
                if v is not None:
                    self.ind.settle(j);self.ref.settle(j)
            self.cursor=max(floor,d.execute("select coalesce(max(seq),0) from Delta").fetchone()[0])
            self.rebuilds+=1
        else:
            for s,j in d.execute("select seq,job from Delta where seq>? order by seq",(self.cursor,)):
                self.ind.settle(j);self.ref.settle(j)
                self.effects+=1
                self.cursor=s

def view(p,cache,now):
    with closing(connect(p)) as d:
        d.execute("begin")
        cache.pull(d)
        cur=d.execute("select sid,epoch from Current where groupid=0").fetchone()
        window=d.execute("select lo,hi from Certificate where sid=? and epoch=?",cur).fetchone()
        report=cache.ind.query(now,window)
        assert report==cache.ref.query(now,window)
        # This direct oracle sees the same source snapshot. It joins and scans
        # explicitly; a maintained factorized direct query has the same cost
        # as the index above for these consumers.
        admitted=d.execute("""select D.cut,D.job from Duty D
            join Current C using(groupid) join Certificate F
            on C.sid=F.sid and C.epoch=F.epoch
            where D.groupid=0 and D.paid is null and D.cut>=? and D.cut>=F.lo
              and D.cut<F.hi order by D.cut,D.job""",(now,)).fetchall()
        assert report==(len(admitted),admitted[0] if admitted else None)
        return report,cur,window,d.execute("select paid from Duty where job=0").fetchone()[0]

def trial(p,N):
    rows=[(i,2+i%16) for i in range(N)]
    with closing(connect(p)) as db:
        db.executescript(SCHEMA)
        db.executemany("insert into Duty values(?,0,?,null)",rows)
        db.execute("insert into Current values(0,'A',0)")
        db.execute("insert into Certificate values('A',0,2,18)")
        db.execute("insert into Current values(1,'D',0)")
        db.execute("insert into Certificate values('D',0,3,4)")
        db.execute("insert into Duty values(?,1,3,null)",(N,))
    cache=Cache(rows)
    late_cache=Cache(rows)
    r0=view(p,cache,0)
    assert r0[0][0]==N
    # Actual A pays old job 0; the first response is lost after commit.
    called(p,"settle",0,"A",0,2,"exact result A",fail="after")
    assert view(p,cache,2)[3]=="exact result A"
    called(p,"bind",0,"B",1,fail="before")
    assert view(p,cache,2)[1]==("A",0)
    called(p,"bind",0,"B",1,fail="after")
    b=view(p,cache,2)
    assert b[1]==("B",1) and b[0]==(0,None) and b[2] is None
    called(p,"settle",N,"D",0,3,"side duty",fail="after")
    called(p,"bind",0,"C",2)
    rev=view(p,cache,2)
    assert rev[1]==("C",2) and rev[0]==(0,None)
    called(p,"offer","B",1,2,18)
    assert view(p,cache,2)==rev # precise absence dependency moved to C
    called(p,"offer","C",2,4,10)
    live=view(p,cache,2)
    assert live[0][0]>0 and live[0][1][0]==4 and live[3]=="exact result A"
    visits=cache.ind.ops
    cut,key=live[0][1]
    called(p,"settle",key,"C",2,cut,"exact result C",fail="after")
    assert view(p,cache,2)[0][0]==live[0][0]-1
    # An old named-result replay needs no current authority; no second effect.
    called(p,"settle",0,"A",0,2,"exact result A")
    assert view(p,cache,2)[3]=="exact result A"
    with closing(connect(p)) as db:
        assert db.execute("select count(*) from Duty where paid is not null").fetchone()[0]==3
        assert db.execute("select paid from Duty where job=?",(N,)).fetchone()==("side duty",)
    assert cache.effects==2 and cache.rebuilds==0
    final=view(p,cache,2)
    called(p,"reclaim",2)
    assert view(p,late_cache,2)==final and late_cache.rebuilds==1
    assert view(p,cache,2)==final and cache.rebuilds==0
    return N,live[0][0],visits,cache.effects,late_cache.rebuilds
def main():
    for n in (32,128,512,2048):
        with TemporaryDirectory() as d:
            print("duties, reopened, range cells, effect deltas, cold rebuilds:",*trial(Path(d)/"source.db",n))
if __name__=="__main__":
    if len(sys.argv)>1:
        _,_,p,op,body,fail=sys.argv
        publish(p,op,json.loads(body),fail)
    else:
        main()
