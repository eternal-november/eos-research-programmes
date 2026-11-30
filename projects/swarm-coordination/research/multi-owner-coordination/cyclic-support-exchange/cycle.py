"""Two exclusive sockets and two coupled live duties, with scoped external staging."""
from pathlib import Path
from subprocess import Popen,PIPE,check_output
from tempfile import TemporaryDirectory
from itertools import product
import sqlite3,sys
from radio_io import Radio

HERE=Path(__file__).resolve().parent

def authority(db,command,*arg):
    with sqlite3.connect(db) as c:
        c.execute("begin immediate")
        if command=="init":
            c.execute("create table holds(spare int,expiry int,offdock int,ready int,held int)")
            c.execute("insert into holds values (?,?,?,?,0)",tuple(map(int,arg)))
        elif command=="deny":
            if c.execute("select held from holds").fetchone()[0]:return "held"
            c.execute("update holds set offdock=0")
            return "changed"
        else:
            assert command=="hold"
            q,e,o,r,_=c.execute("select * from holds").fetchone()
            if not (q and o and e>=11+r and int(arg[0])==5+r):return "no"
            c.execute("update holds set held=1")
            return "held"

def test(spare,expiry,offdock,ready,mode,direct=False):
    with TemporaryDirectory() as t:
        db=Path(t)/"support"
        authority(db,"init",spare,expiry,offdock,ready)
        rpc=[sys.executable,"-B",str(HERE/"cycle.py"),str(db)]
        r=Radio(5)
        p=Popen([HERE/"plant",str(expiry),str(offdock),str(int(mode=="external-cut"))],
                text=True,stdin=PIPE,stdout=PIPE)
        try:
            setup=r.send("0.125","Side","A",b"C",not spare)
            # Staging is authorized only by a delivered offer and a
            # protected upper bound on a safe retreat.
            prepare=(setup[2]==b"C" and expiry>=10)
            print(int(prepare),file=p.stdin,flush=True)
            pad=p.stdout.readline().strip()
            assert pad==("pad 1" if prepare else "pad 0")
            if prepare and mode=="withdraw":assert check_output([*rpc,"deny"],text=True).strip()=="changed"
            with sqlite3.connect(db) as c:_,cap,scope,hold_start,held=c.execute("select * from holds").fetchone()
            delay=-1
            if prepare and pad=="pad 1" and scope:
                # Direct enumerates all allowed departure cuts under the
                # same offered route/expiry; the compressed rule has one cut.
                if direct:
                    feasible=[s for s in range(0,5) if s>=hold_start and 5+s+6<=cap]
                    delay=min(feasible) if feasible else -1
                elif cap>=11+hold_start:delay=hold_start
            if delay>=0:
                out=check_output([*rpc,"hold",str(5+delay)],text=True).strip()
                if out!="held":delay=-1
                elif mode=="after-hold":assert check_output([*rpc,"deny"],text=True).strip()=="held"
            print(delay,file=p.stdin,flush=True)
            final=tuple(map(float,p.stdout.readline().split()))
            p.stdin.close();assert p.wait(timeout=3)==0
            assert r.send("0.75","Side","Far",b"G")[:3]==(1,1,b"G")
            return int(prepare),delay,final,tuple(r.tape)
        finally:
            if p.poll() is None:p.kill();p.wait(timeout=3)
            p.stdout.close();r.close()

def main():
    n=0
    for spare,expiry,offdock,ready,mode in product(range(2),(9,10,11,13),range(2),(0,2),
                                                   ("normal","withdraw","after-hold","external-cut")):
        x=test(spare,expiry,offdock,ready,mode)
        assert x==test(spare,expiry,offdock,ready,mode,True);n+=2
        prep,d,f,_=x
        valid=bool(spare and offdock and expiry>=11+ready and mode!="withdraw")
        assert (d>=0)==valid and f[3]==int(valid) and f[4]==int(not valid)
        assert f[0]==-1 and f[2]>=.99999
        assert (f[1]>=0)==(valid and mode=="external-cut")
    print(n,"native socket exchange paths with matched ordinary scheduler")
    print("one dedicated spare starts recovery but cannot replace a qualified off-dock hold")
    print("withdrawal before departure causes safe retreat; uncommanded loss after departure is not covered")
if __name__=="__main__":
    if len(sys.argv)>1:print(authority(*sys.argv[1:]))
    else:main()
