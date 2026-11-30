"""Finite same-world delta replacement; effect sources and proof owners separate."""
from pathlib import Path
from fractions import Fraction as F
from itertools import permutations,product
from dataclasses import dataclass
import sqlite3, subprocess, sys, tempfile
from collections import Counter
RANGE=tuple(range(4))

def table(a,b):
    return tuple(Counter(zip(a,b))[x] for x in product((0,1),repeat=2))

def seed(db,local,b,joint):
    with sqlite3.connect(db) as c:
        c.executescript("create table world(id int primary key, other int, interface int);"
                        "create table counts(atom int primary key, n int);"
                        "create table scope(version integer, touches integer);"
                        "insert into scope values(0,0);")
        c.executemany("insert into world values(?,?,?)",zip(RANGE,local,b))
        c.executemany("insert into counts values(?,?)",enumerate(joint))

def publish(db,v):
    with sqlite3.connect(db) as c:
        ver,visits=c.execute("select * from scope").fetchone()
        assert v==ver
        t=tuple(a for a, in c.execute("select n from counts order by atom"))
        return v,t,visits

def advance(db,delta_store,want):
    # The registry can send updates out of order. An owner edition is
    # patched only from the exact predecessor it actually holds.
    with sqlite3.connect(delta_store) as d:
        a,b,k=d.execute("select old,new,k from offered").fetchone()
        patch=list(d.execute("select id, was, becomes from rows order by id"))
        assert b==want and b==a+1 and k==len(patch)
    with sqlite3.connect(db) as c:
        c.execute("begin immediate")
        ver,ops=c.execute("select * from scope").fetchone()
        if ver!=a:return
        for h,was,new in patch:
            q=c.execute("select other,interface from world where id=?",(h,)).fetchone()
            v,stored=q
            assert was==stored and was!=new
            c.execute("update counts set n=n-1 where atom=?",(2*v+was,))
            c.execute("update counts set n=n+1 where atom=?",(2*v+new,))
            c.execute("update world set interface=? where id=?",(new,h))
        assert c.execute("select min(n) from counts").fetchone()[0]>=0
        c.execute("update scope set version=?, touches=?",(b,ops+len(patch)))

def certify(db,a,b,old,new):
    # Trusted finite source qualifier. Both vectors are on the same
    # calibrated world IDs with fixed mass, not unrelated samples.
    # The scan cost is paid here and counted; no assumed native observer
    # exports only changed outcomes.
    rows=[(h,x,y) for h,(x,y) in enumerate(zip(old,new)) if x!=y]
    with sqlite3.connect(db) as d:
        d.executescript("create table offered(old int,new int,k int);"
                        "create table rows(id int primary key,was int,becomes int);")
        d.execute("insert into offered values(?,?,?)",(a,b,len(rows)))
        d.executemany("insert into rows values(?,?,?)",rows)
    return len(old),len(rows)

@dataclass(frozen=True)
class Manifest:
    # This fixture's trusted authority selects which B semantics governs
    # the claim at this cut. Two publishers may have different local ages.
    current_b:int

def mixed_risk(x,y):
    assert x[0]+x[2]==y[0]+y[2] # B-clear marginals match
    return 1-max(F(0),F(x[0]+y[0]-(x[0]+x[2]),len(RANGE)))

def select(m,a,c):
    # Matching numerical margins never substitutes for current semantics.
    if a[0]!=m.current_b or c[0]!=m.current_b:return 'unqualified'
    return 'admit' if mixed_risk(a[1],c[1])<=F(7,8) else 'cap'

def killable_owner(db,ds,want):
    # Real separate writer processes; no shared DB or writer transaction.
    subprocess.run([sys.executable,'-B',__file__,str(db),str(ds),str(want)],check=True)

def sample(db):
    with sqlite3.connect(db) as c:
        v,visits=c.execute("select * from scope").fetchone()
    return publish(db,v)

def main():
    from measured import measure, source, replay, BASE, THETA
    by=measure()
    a,b,c=map(tuple,zip(*by['old']))
    an,bn,cn=map(tuple,zip(*by['rebound']))
    assert (a,c)==(an,cn) and by['old']==by['moved']
    assert sorted(b)==sorted(bn) and b!=bn and table(c,b)==table(c,bn)
    assert mixed_risk(table(a,b),table(c,bn))==F(3,4)
    assert mixed_risk(table(a,bn),table(c,bn))==1
    for v in by.values():
        aa,bb,cc=map(tuple,zip(*v))
        assert mixed_risk(table(aa,bb),table(cc,bb))==F(sum(any(x) for x in v),len(v))
    orders=0
    live=0
    poses=source({t+x for t in BASE.values() for x in THETA})
    def at_cut(version,stage,dbs):
        nonlocal live
        names=('old','moved','rebound')
        for h,lost in product(range(4),(False,True)):
            def current(stamp):
                if stamp is None:return 'unqualified'
                if stage=='full':
                    v=tuple(map(sample,dbs))
                    assert all(p[0]==stamp for p in v)
                    out=select(Manifest(stamp),*v)
                else:
                    out=select(Manifest(stamp),*map(sample,dbs))
                    assert out=='unqualified'
                return out
            bits,tape=replay(poses,THETA[h],names[version],current,lost)
            def recompile(stamp):
                if stamp is None or stage!='full':return 'unqualified'
                aa,bb,cc=map(tuple,zip(*by[names[stamp]]))
                return 'admit' if mixed_risk(table(aa,bb),table(cc,bb))<=F(7,8) else 'cap'
            assert (bits,tape)==replay(poses,THETA[h],names[version],recompile,lost)
            assert by[names[version]][h]==bits
            activated=any(g[2]==b'E' for _,g in tape)
            assert activated==(stage=='full' and version<2 and not lost)
            live+=1
    for first,second in product(tuple(permutations(range(2))),repeat=2):
        with tempfile.TemporaryDirectory() as root:
            root=Path(root)
            dbs=[root/'A.sqlite',root/'C.sqlite']
            for db,x in zip(dbs,(a,c)):seed(db,x,b,table(x,b))
            d1=root/'same.sqlite';d2=root/'changed.sqlite'
            assert certify(d1,0,1,b,b)==(4,0)
            assert certify(d2,1,2,b,bn)==(4,2)
            v0=tuple(map(sample,dbs))
            assert select(Manifest(0),*v0)=='admit'
            at_cut(0,'full',dbs)
            # An update with a missing predecessor applies no effect.
            for db in dbs:killable_owner(db,d2,2)
            assert tuple(map(sample,dbs))==v0
            for version,order,ds,result in ((1,first,d1,'admit'),(2,second,d2,'cap')):
                m=Manifest(version)
                assert select(m,*map(sample,dbs))=='unqualified'
                at_cut(version,'before',dbs)
                killable_owner(dbs[order[0]],ds,version)
                assert select(m,*map(sample,dbs))=='unqualified'
                at_cut(version,'partial',dbs)
                killable_owner(dbs[order[1]],ds,version)
                assert select(m,*map(sample,dbs))==result
                at_cut(version,'full',dbs)
                again=tuple(map(sample,dbs))
                # Retried delivery neither regresses the edition nor repeats the delta.
                for db in dbs:killable_owner(db,ds,version)
                assert tuple(map(sample,dbs))==again
                want_b=b if version==1 else bn
                assert again==tuple((version,table(x,want_b),(version-1)*2) for x in (a,c))
            orders+=1
    late=0
    # Receipt is not automatically a hold until use. A previously honest
    # manifest can be overtaken by an independent source change.
    ma,mb,mc=map(tuple,zip(*by['moved']))
    snapshot=((1,table(ma,mb),0),(1,table(mc,mb),0))
    def stale_view(stamp):
        return 'unqualified' if stamp is None else select(Manifest(stamp),*snapshot)
    for h,refresh in product(range(4),(False,True)):
        mode,tape=replay(poses,THETA[h],'rebound',stale_view,False,1,refresh)
        assert any(mode)
        assert any(q[2]==b'E' for _,q in tape)==(not refresh)
        late+=1
    print(late,"delayed scope controls: honest earlier stamp can authorize an unsafe late activation")
    print(live,"physical response checks matched to full pair recomputation with same manifest availability")
    print(orders,'two-handoff delivery orders through independent writer processes')
    print('same B margin and BC table; coherent risk 3/4 then 1; mixed old AB would still pass at 3/4')
    print('two source scans of four rows each; two affected rows per proof owner vs four-row full rebuild')
if __name__=='__main__':
    if len(sys.argv)>1:advance(*sys.argv[1:3],int(sys.argv[3]))
    else:main()
