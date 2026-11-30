"""Safe transient versus a reset-induced cycle with the same physical debits."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os,sqlite3
from subprocess import run
import sys
from recurrence import limits,earn,check_on_finite_bank
from radio_io import Radio
HERE=Path(__file__).resolve().parent
E=((0,1,-2),(1,2,1),(2,3,-1),(3,2,1))
NEW=E+((2,0,0),)

def commit(path):
    with sqlite3.connect(path) as c:
        c.execute("insert into done values ('initial')")
        c.commit()
    os._exit(71)

def pilot(qualified):
    with TemporaryDirectory() as t:
        ledger=Path(t)/"history"
        with sqlite3.connect(ledger) as c:c.execute("create table done(id text primary key)")
        r=Radio(6)
        try:
            first=r.send("0.125","A","J",b"OO",True)
            assert first[:3]==(1,0,None)
            q=earn(1)
            p=run([sys.executable,"-B",str(HERE/"reset.py"),str(ledger)])
            assert p.returncode==71
            # The tracker can restart without losing physical budget. A
            # cold history adapter either carries actual retirement or
            # (negative arm) silently resets the boot phase.
            with sqlite3.connect(ledger) as c:already=c.execute("select id from done").fetchone()==("initial",)
            phase=2 if already and qualified else 0
            size=1 if phase==2 else 2
            if q>=size:
                for k in range(3):
                    b=b"S"*size
                    assert r.send(str(2*k+2.125),"A","J",b)[:3]==(1,1,b)
                    q-=size;q+=earn(1)
                fit=True
            else:fit=False
            assert r.send("12","Side","Far",b"G")[:3]==(1,1,b"G")
            return fit,q
        finally:r.close()

def main():
    assert limits(4,E,0)==(2,2) and check_on_finite_bank(4,E,0,2,2)
    assert limits(4,NEW,0)==(float("inf"),float("inf"))
    assert not check_on_finite_bank(4,NEW,0,2,2)
    assert pilot(True)==(True,1) and pilot(False)==(False,1)
    print("a safe single transient loses the uniform guarantee if a reset can repeat it")
    print("actual committed phase and old paid debit survive the worker exit; no independent diagnostic is dropped")
if __name__=="__main__":
    if len(sys.argv)>1:commit(sys.argv[1])
    else:main()
