"""Trusted source scope closure, indexed exceptions and local effect ledger."""
from contextlib import closing
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import json,os,sqlite3,sys
from sparse import Mask,digest,exact

def connect(p):
    c=sqlite3.connect(p,isolation_level=None)
    c.execute("pragma synchronous=full")
    return c

def seed(p,rows):
    with closing(connect(p)) as d:
        d.executescript("""
          create table Duties(j integer primary key,t int not null,paid text);
          create table Binding(generation int,supplier text);
          insert into Binding values (0,'none');
          create table Seals(generation int primary key,supplier text,
                             lo int,hi int,n int,h text);
          create table Exceptions(generation int,j int,primary key(generation,j));
          create table Side(result text primary key);
        """)
        d.executemany("insert into Duties values(?,?,null)",rows)

def effect(p,op,args,fail):
    with closing(connect(p)) as d:
        d.execute("begin immediate")
        if op=="expose":
            scope,excluded=args
            s,e,l,h=scope
            assert d.execute("select generation from Binding").fetchone()[0]<e
            d.execute("update Binding set generation=?,supplier=?",(e,s))
            assert len(set(excluded))==len(excluded)
            for j in excluded:
                assert d.execute("select j from Duties where j=?",(j,)).fetchone()==(j,)
            d.executemany("insert into Exceptions values(?,?)",[(e,j) for j in excluded])
            # This source's complete table is the same exclusion predicate
            # its effect transaction consumes. The digest is byte-identity
            # evidence, not a proof that an arbitrary physical plant fits it.
            rows=[x for x, in d.execute(
                "select j from Exceptions where generation=? order by j",(e,))]
            d.execute("insert into Seals values(?,?,?,?,?,?)",(e,s,l,h,len(rows),digest(scope,rows)))
        elif op=="settle":
            scope,t,j,msg=args
            s,e,l,h=scope
            slot,paid=d.execute("select t,paid from Duties where j=?",(j,)).fetchone()
            if paid is None:
                assert d.execute("select supplier,generation from Binding").fetchone()==(s,e)
                assert d.execute("select lo,hi from Seals where generation=?",(e,)).fetchone()==(l,h)
                assert l<=t<h and t==slot
                assert not d.execute("select j from Exceptions where generation=? and j=?",(e,j)).fetchall()
                d.execute("update Duties set paid=? where j=?",(msg,j))
            else:
                assert paid==msg
        elif op=="side":
            d.execute("insert into Side values(?)",tuple(args))
        else:raise AssertionError(op)
        if fail=="pre":os._exit(81)
        d.commit()
        if fail=="post":os._exit(82)

def call(db,op,*args,fail="none"):
    r=run([sys.executable,"-B",__file__,"child",str(db),op,json.dumps(args),fail],
          capture_output=True,text=True)
    assert r.returncode=={"pre":81,"post":82,"none":0}[fail],r.stderr

def read(db,drop=False):
    with closing(connect(db)) as d:
        d.execute("begin")
        s,e=d.execute("select supplier,generation from Binding").fetchone()
        l,h,n,sha=d.execute("select lo,hi,n,h from Seals where generation=? and supplier=?",(e,s)).fetchone()
        rows=tuple(j for j, in d.execute("select j from Exceptions where generation=? order by j",(e,)))
        return ((s,e,l,h),n,sha,rows[:-1] if drop else rows)

def actual(db,scope,now):
    s,e,l,h=scope
    with closing(connect(db)) as d:
        ans=d.execute("""select t,j from Duties D where paid is null
          and t>=? and t>=? and t<? and not exists
          (select 1 from Exceptions E where E.generation=? and E.j=D.j)
          order by t,j""",(now,l,h,e)).fetchall()
    return len(ans),ans[0] if ans else None

def fixture(db,N):
    J=[(j,2+j%8) for j in range(N)]
    seed(db,J)
    a,b,c=("A",1,2,10),("B",2,2,9),("C",3,3,8)
    rec=Mask(J)
    call(db,"expose",a,[])
    assert rec.accept(a,read(db))
    call(db,"settle",a,2,0,"archive:A/0",fail="post")
    with closing(connect(db)) as d:
        assert d.execute("select paid from Duties where j=0").fetchone()==("archive:A/0",)
    rec.settle(0)
    call(db,"expose",b,[1,3,8],fail="pre")
    assert read(db)[0]==a
    oa=read(db)
    call(db,"expose",b,[1,3,8],fail="post")
    assert rec.view(b,2) is None and not rec.accept(b,oa)
    assert not rec.accept(b,read(db,drop=True))
    assert rec.view(b,2) is None
    call(db,"side","independent-service")
    full=read(db)
    assert rec.accept(b,full) and rec.view(b,2)==actual(db,b,2)
    t,j=rec.view(b,2)[1]
    call(db,"settle",b,t,j,"receipt:B/next")
    rec.settle(j)
    assert rec.view(b,2)==actual(db,b,2)
    call(db,"expose",c,[2,3,8],fail="post")
    assert not rec.accept(c,full) and rec.view(c,3) is None
    old=rec.edits
    assert rec.accept(c,read(db))
    assert rec.edits-old==len({1,2}-rec.paid)
    assert all(rec.view(c,x)==actual(db,c,x) for x in range(11))
    call(db,"settle",a,2,0,"archive:A/0")
    with closing(connect(db)) as d:
        assert d.execute("select * from Side").fetchall()==[("independent-service",)]
        assert d.execute("select count(*) from Duties where paid is not null").fetchone()==(2,)
    return (N,rec.edits,rec.view(c,3)[0])

def main():
    for N in (32,128,512,2048):
        with TemporaryDirectory() as x:
            print("rows, overlay edits, now-admittable:",*fixture(Path(x)/"source.db",N))
if __name__=="__main__":
    if len(sys.argv)>1:
        _,_,path,op,args,fail=sys.argv
        effect(path,op,json.loads(args),fail)
    else:
        main()
