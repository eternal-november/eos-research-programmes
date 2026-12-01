"""Draft F15: acting route rebind changes a risk couple without changing past."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import subprocess,sqlite3,sys
sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
from radio_io import Radio

D=Path(__file__).resolve().parent
W=tuple(product(range(2),repeat=2))
def read_old(e,a,b):
    rs=''.join(f"0 {2*k if k<=4 else max(0,16-2*k)}\n" for k in range(1,17))
    out=subprocess.check_output((str(D/'rail'),"4" if (a,b)==(0,e) else "-32"),input=rs,text=True)
    tag,_,y,denied=out.splitlines()[-1].split()
    assert tag=="done"
    return int(y),int(denied)

def folded(flip,spare):
    # Per-atom model of the fixed fallback, checked by actual rails.
    # The older event's meaning never uses the new route catalogue.
    return tuple(sum(Q(1,4) for a,b in W
                     if (a,b)==(0,e) or (not spare and (a,b)==(0,e^flip)))
                 for e in (0,1))

def joined(e,a,b,flip,when,lose,stale):
    r=Radio(1)
    p=subprocess.Popen((str(D/'rail'),"-32"),stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    old=read_old(e,a,b)
    try:
        with sqlite3.connect(":memory:") as src,sqlite3.connect(":memory:") as local:
            src.executescript("create table route(b int primary key,path int); insert into route values(0,0),(1,1);")
            local.executescript("""
              create table proof(revision int primary key,flip int,exclusive real);
              insert into proof values(0,0,0.75);
              create table old(x int,denied int);
              create trigger no_rewrite before update on old begin select raise(abort,'immutable');end;
              create trigger no_delete before delete on old begin select raise(abort,'immutable');end;
            """)
            local.execute("insert into old values(?,?)",old)
            if flip:
                with src:src.execute("update route set path=1-path")
            arrived=r.send(str(float(when)),"Surface2","Private",b"1" if flip else b"0",lose)[2]
            if arrived:
                local.execute("insert into proof values(1,?,3)",(int(arrived),))
            # Early receiver placement is available only with the proved
            # new route reservation and concrete earlier staging window.
            # Retain exactly the same older required packet in every run.
            reserve=bool(arrived==b"1" and when==Q(3,8))
            if reserve:assert r.send(".5","J","Side",b"O")[2]==b"O"
            selection=local.execute("select flip from proof where exclusive>1 order by revision desc").fetchone()
            prediction=folded(0,False) if stale and not arrived else None if selection is None else folded(selection[0],reserve)
            q=None
            if prediction is not None:q=max(prediction)<=Q(1,3)
            u=v=0
            for k in range(1,17):
                z=max(0,2*(k-10))
                yspeed=max(0,2*(k-4))
                x=max(-z,min(z,u));y=max(-yspeed,min(yspeed,v))
                print(x,y,file=p.stdin,flush=True)
                if k==4:
                    tag,_,y0=p.stdout.readline().split();assert tag=="cut" and y0=="0"
                    route=src.execute("select path from route where b=?",(b,)).fetchone()[0]
                    got=r.send("1.25","C" if route==0 else "A","J",bytes([a]),route==e)[2]
                    v=(24 if got[0]==b else -24) if got is not None else 0 if reserve else 12 if b else -12
                if k==6 and not reserve:assert r.send("1.375","J","Side",b"O")[2]==b"O"
                if k==10 and reserve:
                    dropped=b if got is None else 1-b
                    sent=r.send("1.625","J","A",bytes([dropped]))[2]
                    assert sent is not None
                    u=-12 if a==sent[0] else 12
            tag,xf,yf,rejected=p.stdout.readline().split()
            assert tag=="done" and int(rejected)==0
            gap=80+int(yf)-int(xf)
            fail=gap<92 if a==b else gap>68
            assert r.send("2.04","B","Far",b"G")[2]==b"G"
            assert local.execute("select * from old").fetchall()==[old]
            return bool(old[0]),fail,q,got is not None
    finally:
        r.close();p.stdin.close();assert p.wait(timeout=4)==0

if __name__=="__main__":
    cases=((0,Q(3,8),False,False),(1,Q(3,8),False,False),(1,Q(7,8),False,False),
           (1,Q(7,8),True,False),(1,Q(7,8),True,True))
    for f,w,l,s in cases:
        for e in (0,1):
            rows=[joined(e,a,b,f,w,l,s) for a,b in W]
            risk=Q(sum(o or n for o,n,_,_ in rows),4)
            assert Q(sum(o for o,_,_,_ in rows),4)==Q(1,4)
            assert Q(sum(g for _,_,_,g in rows),4)==Q(1,2)
            expect=Q(1,4) if not f or w==Q(3,8) and not l else Q(1,2)
            assert risk==expect
            assert {q for _,_,q,_ in rows}=={(expect<=Q(1,3)) if not l else (True if s else None)}
    print("40 route reassignment cases: both marginal report and old outcome frequencies unchanged")
    print("late or missing successor proof invalidates overlap; earned early sender reservation restores original union cap")
