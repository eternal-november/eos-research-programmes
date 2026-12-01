"""Compose separate prior effect, delayed evidence and native forward budget."""
from itertools import product
from pathlib import Path
from fractions import Fraction as Q
import subprocess
import sqlite3
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
from radio_io import Radio

W=tuple(product(range(2),repeat=2))

def old_motion(stop):
    # Separate rail job before the formation. Its command is fixed and
    # it must regain a zero-displacement station at its own deadline.
    # The stop is from the declared joint tape; the fixture result is
    # measured from the actual old controller's position after its run.
    req=((0,2*k if k<=4 else max(0,16-2*k)) for k in range(1,17))
    seg=subprocess.run((str(HERE/'rail'),"4" if stop else "-32"),
                       input="".join(f"{x} {y}\n" for x,y in req),
                       text=True,capture_output=True,check=True)
    _,x,y,denials=seg.stdout.splitlines()[-1].split()
    assert int(x)==0
    return int(y),int(denials)

def drive(mode,link,e,a,b,seed):
    old=old_motion(a==0 and b==(e if link=="overlap" else 1-e))
    # Only the scorer reads the old outcome. Neither control policy nor
    # radio adapter gets this private historic tape atom or result.
    with sqlite3.connect(":memory:") as ledger:
        ledger.executescript("""
        create table prior(id text primary key, endpoint int, denied int);
        create trigger no_prior_rewrite before update on prior begin
            select raise(abort,'old effect immutable'); end;
        create trigger no_prior_delete before delete on prior begin
            select raise(abort,'old effect immutable'); end;
        """)
        ledger.execute("insert into prior values('carried',?,?)",old)
        ledger.commit()
        new=_formation(mode,e,a,b,seed)
        original,=ledger.execute("select endpoint from prior where id='carried'").fetchone()
        return original!=0,not new

def _formation(mode,e,a,b,seed):
    p=subprocess.Popen([str(HERE/'rail'),"-32"],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    radio=Radio(1)
    u=12*(1 if a!=seed else -1) if mode=="mixed" else 0
    active=0
    v=0
    if mode=="forward":assert radio.send(".5","J","Side",b"O")[2]==b"O"
    try:
        for k in range(1,17):
            s=max(0,2*(k-active));z=max(0,2*(k-4))
            x=max(-s,min(s,u));y=max(-z,min(z,v))
            print(x,y,file=p.stdin,flush=True)
            if k==4:
                assert p.stdout.readline().split()[0]=="cut"
                got=radio.send("1.25","C","J",bytes([a]),b==e)[2]
                # The right uses b, the global exact-one-erasure premise,
                # and its own receipt or qualified timeout. Hidden a is
                # never fed to its controller when the notice is erased.
                profile=b if got is None else 1-b
                assert profile==e and bool(got)==(b!=e)
                if got is not None:
                    v=24 if got[0]==b else -24
                elif mode=="fixed":
                    # Left zero in each word: keep a=1 served by choosing
                    # the sole direction for that grade on this branch.
                    v=12 if b==1 else -12
                elif mode=="mixed" and b!=seed:
                    # Known shared coin. If it protects the other loss
                    # profile, preserve a=1 with an exact extreme. The
                    # other erased world may miss its deadline safely.
                    v=24 if b==1 else -24
                else:v=0
                if mode!="forward":assert radio.send("1.375","J","Side",b"O")[2]==b"O"
            if k==10:
                rec=radio.send("1.625","J","A",bytes([profile]))
                if mode=="forward":
                    assert rec[:2]==(1,1)
                    u=12*(1 if a!=rec[2][0] else -1)
                    active=10
                else:assert rec[:3]==(0,0,None)
        tag,x,y,refused=p.stdout.readline().split()
        assert tag=="done" and int(refused)==0
        assert radio.send("2.04","B","Far",b"G")[2]==b"G"
        gap=80+int(y)-int(x)
        return bool(gap>=92 if a==b else gap<=68)
    finally:
        radio.close()
        p.stdin.close();assert p.wait(timeout=4)==0

def main():
    for mode,link in product(("fixed","mixed","forward"),("overlap","disjoint")):
        stats=[]
        for e in range(2):
            rows=[drive(mode,link,e,a,b,s)
                  for a,b in W for s in (range(2) if mode=="mixed" else (0,))]
            rates=tuple(Q(sum(bool(f(o,n)) for o,n in rows),len(rows))
                        for f in (lambda o,n:o,lambda o,n:n,lambda o,n:o or n,lambda o,n:o and n))
            stats.append(rates)
        expected={
            ("fixed","overlap"):(Q(1,4),Q(1,4),Q(1,4),Q(1,4)),
            ("fixed","disjoint"):(Q(1,4),Q(1,4),Q(1,2),Q(0)),
            ("mixed","overlap"):(Q(1,4),Q(1,8),Q(1,4),Q(1,8)),
            ("mixed","disjoint"):(Q(1,4),Q(1,8),Q(3,8),Q(0)),
        }
        assert stats[0]==stats[1]==expected.get((mode,link),(Q(1,4),Q(0),Q(1,4),Q(0)))
        print(mode,link,"older, new, union, intersection:",*stats[0])

if __name__=="__main__":main()
