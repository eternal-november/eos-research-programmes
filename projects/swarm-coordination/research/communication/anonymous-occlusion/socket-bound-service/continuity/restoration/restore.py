"""Recover a partially actuated load by returning the proved physical carrier."""
from pathlib import Path
from subprocess import Popen,PIPE,check_output,run
from tempfile import TemporaryDirectory
import sqlite3,sys
from itertools import product
from continuity import owned
from radio_io import Radio

HERE=Path(__file__).resolve().parent

def update(source,enabled,guard,shared,latest):
    with sqlite3.connect(source) as db:
        db.execute("begin immediate")
        db.execute("update route set allowed=?,exclusive_meter=?,shared_cut=?,deadline=?", 
                   (enabled,guard,shared,latest))

def decide(delta,params,direct):
    allowed,exclusive,shared_cut,deadline=params
    if not exclusive:return 0
    if direct:
        options=(0,1,2)
        # Below the scheduled native return stage, use parity on the
        # actual qualified view, not a hidden robot name.
        fits=[j for j in options if j and (delta+j-1==1) and
             (j==1 or (allowed and not shared_cut and deadline>=2048))]
        return fits[0] if fits else 0
    if delta==1:return 1
    assert delta==0
    return 2 if allowed and not shared_cut and deadline>=2048 else 0

def trial(initial,moved,allowed,observed,conflict,deadline,direct):
    with TemporaryDirectory() as t:
        journal=Path(t)/"local";owned(journal,"init",0)
        with sqlite3.connect(journal) as c:
            c.execute("create table route (allowed int,exclusive_meter int,shared_cut int,deadline int)")
            c.execute("insert into route values (0,0,0,0)")
        args=[sys.executable,"-B",str(HERE/"restore.py"),str(journal)]
        p=Popen([HERE/"plant",str(initial),str(moved),"0"],text=True,stdin=PIPE,stdout=PIPE)
        radio=Radio(5)
        try:
            print(0,file=p.stdin,flush=True)
            assert p.stdout.readline().strip()=="first-impulse 1"
            z=run([sys.executable,"-B",str(HERE/"continuity.py"),str(journal),"first"],capture_output=True)
            assert z.returncode==73,z.stderr
            view=p.stdout.readline().split();assert view[:2]==["left","right"]
            # The separate owner administratively installs a bounded move
            # window; it cannot use the other job's reserved cut.
            check_output([*args,str(allowed),str(observed),str(conflict),str(deadline)])
            with sqlite3.connect(journal) as c:params=c.execute("select * from route").fetchone()
            retry=radio.send("1.125","A","J",b"O")
            assert retry[:3]==(1,1,b"O") and owned(journal,"read")=="first-impulse 1"
            action=decide(int(view[2]),params,direct)
            print(action,file=p.stdin,flush=True)
            final=tuple(map(int,p.stdout.readline().split()))
            p.stdin.close();assert p.wait(timeout=3)==0
            assert radio.send("2.5","Side","Far",b"G")[:3]==(1,1,b"G")
            return tuple(view),params,action,final,radio.tape
        finally:
            if p.poll() is None:p.kill();p.wait(timeout=3)
            p.stdout.close();radio.close()

def main():
    n=0
    for initial,moved,allowed,seen,conflict,d in product(range(2),range(2),range(2),range(2),range(2),(2047,2048)):
        z=trial(initial,moved,allowed,seen,conflict,d,False)
        assert z==trial(initial,moved,allowed,seen,conflict,d,True)
        n+=2
        expected=0 if not seen else 1 if not moved else 2 if allowed and not conflict and d==2048 else 0
        assert z[2]==expected and z[3][-1]==bool(expected)
        if not expected:assert z[3][2:4]==((1,0) if initial else (0,1))
    print(n,"matched native traces: a restored occupant can receive the second stroke")
    print("the original impulse persists when the later route or sensing is not qualified")
if __name__=="__main__":
    if len(sys.argv)>1:update(sys.argv[1],*map(int,sys.argv[2:]))
    else:main()
