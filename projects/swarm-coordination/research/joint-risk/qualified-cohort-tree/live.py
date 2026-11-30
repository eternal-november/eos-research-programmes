"""Native socket-independent support slots can invalidate old risk evidence."""
from fractions import Fraction
from math import sqrt
from pathlib import Path
from subprocess import Popen,PIPE,check_output
from tempfile import TemporaryDirectory
import sqlite3,sys
from certificate import *
from radio_io import Radio

HERE=Path(__file__).resolve().parent
BASE={"A":1780,"B":1350,"C":1100}
ORD=("A","B","C")
THETA=(0,600,1200,1800)
T=sqrt(2)
CAP=Fraction(7,8)
# A versioned local authority can grant temporary permits for these
# named reports. Every granted slot has physically placed relay support.
WINDOWS={"base":(),"hole":(("B",1950,1950),),
         "retree":(("B",1350,1950),),
         "preserved":(("B",1950,1950),("A",2380,2380))}

def push(db,v,disclose):
    with sqlite3.connect(db) as c:
        c.execute("begin immediate")
        c.execute("delete from windows")
        c.executemany("insert into windows values (?,?,?)",WINDOWS[v])
        c.execute("update grant set epoch=epoch+1, disclose=?",(int(disclose),))

def source(cuts):
    # Forced wall at 512; independently installed elevated relay 1309.
    events=sorted({512,*cuts})
    p=Popen([HERE/"plant","1309",*map(str,events)],text=True,stdin=PIPE,stdout=PIPE)
    out={}
    for i in events:
        j,a,b,r=map(float,p.stdout.readline().split());assert i==j
        out[i]=(a*b/(a+b)<=.3,bool(r))
        print(int(i==512),file=p.stdin,flush=True)
    f=tuple(map(float,p.stdout.readline().split()))
    assert f[:2]==(512,-1)
    p.stdin.close();assert p.wait(timeout=3)==0;p.stdout.close()
    return out

def read_source(db):
    with sqlite3.connect(db) as c:
        epoch,atom=c.execute("select * from grant").fetchone()
        windows=tuple(c.execute("select * from windows order by name,begin,end"))
        return epoch,bool(atom),windows

def replay(window,observed):
    cohorts=[];tapes=[]
    for x in THETA:
        cohort=set();rf=Radio(8)
        try:
            for cut,name in sorted((BASE[k]+x,k) for k in ORD):
                serial=cut*T/4096
                direct,relay=observed[cut]
                scope=any(y==name and m<=cut<=n for y,m,n in window)
                if not direct and relay and scope:
                    q=rf.send(str(serial),name,"J",b"R")
                    assert q[:3]==(1,1,b"R")
                    answer=rf.send(str(serial+1/64),"J","Far",q[2])
                else:answer=rf.send(str(serial),name,"Far",b"R",not direct)
                assert answer[0]==1
                if answer[2] is None:cohort.add(ORD.index(name))
            assert rf.send("2","Side","Far",b"G")[:3]==(1,1,b"G")
            cohorts.append((frozenset(cohort),Fraction(1,4)));tapes.append(tuple(rf.tape))
        finally:rf.close()
    return cohorts,tapes

def capture(db,old,observed_scope,measured,permit_retune,read_dc):
    # Qualified replay is the source's complete finite envelope; the
    # downstream keeper is not given the future realized cohort.
    epoch,provide,windows=observed_scope
    if read_source(db)!=observed_scope:return None
    p,w=stats(3,measured)
    used=old
    if not exact(used,measured) and permit_retune:
        used=mst(3,w)
    bound=raw(used,p,w)
    if exact(used,measured):return epoch,"exact",bound,used
    if provide and read_dc:return epoch,"corrected",bound-correct(used,measured),used
    return epoch,"upper",min(Fraction(1),bound),used

def admit(db,c):
    with sqlite3.connect(db) as sql:
        sql.execute("begin immediate")
        epoch=sql.execute("select epoch from grant").fetchone()[0]
        if c[0]!=epoch:return "stale"
        if c[2]>CAP:return "uncertified"
        sql.execute("insert into commits values (?)",(epoch,))
        return "committed"

def main():
    observed=source({t+x for t in BASE.values() for x in THETA})
    old=((0,1),(1,2))
    n=0
    for version in WINDOWS:
        for disclose in (0,1):
            with TemporaryDirectory() as t:
                db=Path(t)/"risk"
                with sqlite3.connect(db) as c:
                    c.executescript("create table grant(epoch int,disclose int);insert into grant values (0,0);"
                                    "create table windows(name text,begin int,end int);"
                                    "create table commits(epoch int);")
                check_output([sys.executable,"-B",str(HERE/"live.py"),str(db),version,str(disclose)])
                snapshot=read_source(db)
                _,_,window=snapshot
                rows,tapes=replay(window,observed)
                assert union(rows)==Fraction(3,4)
                c=capture(db,old,snapshot,rows,True,True);assert c is not None
                if version=="hole":
                    assert c[1:3]==(("corrected",Fraction(3,4)) if disclose else ("upper",1))
                    assert admit(db,c)==("committed" if disclose else "uncertified")
                else:
                    assert c[1:3]==("exact",Fraction(3,4)) and admit(db,c)=="committed"
                    assert (c[3]!=old)==(version=="retree")
                if version=="preserved":
                    failed={i for i,(s,_) in enumerate(rows) if 1 in s}
                    assert failed=={0,2}
                before=c
                check_output([sys.executable,"-B",str(HERE/"live.py"),str(db),"base" if version!="base" else "hole","0"])
                assert admit(db,before)=="stale"
                assert capture(db,old,snapshot,rows,True,True) is None
                n+=len(tapes)
    print(n,"native weighted-source missions, direct full-union reference=3/4")
    print("same tree can survive fragmentation; retree or conditioned correction only when needed")
    print("without authorized correction the broken support gets upper bound one, not a false exact pass")
if __name__=="__main__":
    if len(sys.argv)>1:push(sys.argv[1],sys.argv[2],int(sys.argv[3]))
    else:main()
