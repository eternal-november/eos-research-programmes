"""Equal initial weighted reports need not reconstruct an observed derivative."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import check_output
from itertools import product
import sqlite3,sys
from frontier import summary,val,simulate
from radio_io import Radio

HERE=Path(__file__).resolve().parent
L0=((0,1,2),(0,2,1))
L1=((0,2,1),(1,0,2))
ORIGINAL=tuple(summary(w,{0,1},{2}) for w in (L0,L1))
REMAIN=tuple(tuple(o[1:] for o in w if o[0]==0) for w in (L0,L1))
S=(1,1,1)

def allow(db,kind):
    with sqlite3.connect(db) as c:
        c.execute("begin immediate")
        assert c.execute("select id from actual order by rank").fetchall()==[("D0",),("X",)]
        c.execute("insert into qualification values (1,?)",(kind,))

def run(kind,retained,direct,actual):
    assert ORIGINAL[0]==ORIGINAL[1]
    with TemporaryDirectory() as t:
        db=Path(t)/"actual"
        r=Radio(6)
        try:
            q=2
            assert r.send("0.125","A","J",b"K")[:3]==(1,1,b"K")
            q-=1
            # Another already owed, independent report uses the shared bank.
            assert r.send("0.25","C","Far",b"X")[:3]==(1,1,b"X")
            q-=1
            with sqlite3.connect(db) as c:
                c.executescript("create table actual(rank int,id text);insert into actual values(0,'D0'),(1,'X');"
                                "create table qualification(epoch int,mode int);")
            if retained:check_output([sys.executable,"-B",str(HERE/"residual.py"),str(db),str(kind)])
            # Old evidence still records exactly D0 first. No runtime query
            # gets the residual queue except this independently allowed issuer.
            with sqlite3.connect(db) as c:
                anchor=c.execute("select id from actual where rank=0").fetchone()[0]
                receipt=c.execute("select * from qualification").fetchone()
            assert anchor=="D0" and q==0
            modes=(receipt[1],) if receipt else (0,1)
            tails=set(t for j in modes for t in REMAIN[j])
            if direct:
                ok=all(simulate(o,{1},S,q,2) is not None for o in tails)
            elif receipt:
                ok=val(summary(tails,{1},{2}),{1},{2},S,q,2) is not None
            else:
                # The prior profile is exact at its old interface but does
                # not descend through receipt of D0 to an exact profile now.
                ok=False
            if ok:
                for j,e in enumerate(REMAIN[kind][actual%len(REMAIN[kind])],3):
                    if e==2:
                        v,pose,work,offered,imp=map(float,check_output([HERE/"plant","recuperate"],text=True).split())
                        assert (v,work,offered,imp)==(0,1,1,2)
                        q=min(2,q+int(offered))
                    else:
                        assert q>=1
                        assert r.send(str(j/8),"B","J",b"R")[:3]==(1,1,b"R");q-=1
            assert r.send("0.75","Side","Far",b"G")[:3]==(1,1,b"G")
            return ok,q,tuple(r.tape)
        finally:r.close()

def main():
    assert ORIGINAL[0]==ORIGINAL[1]
    assert REMAIN==(((1,2),(2,1)),((2,1),))
    assert val(summary(REMAIN[0],{1},{2}),{1},{2},S,0,2) is None
    assert val(summary(REMAIN[1],{1},{2}),{1},{2},S,0,2)==0
    n=0
    for k,f,u in product(range(2),range(2),range(2)):
        x=run(k,f,False,u)
        assert x==run(k,f,True,u)
        assert x[0]==bool(k==1 and f)
        n+=2
    print(n,"native observed-prefix controls: full old signed profiles equal, certified suffixes differ")
    print("only actual residual-order qualification supports the latter recovery after the older paid duty")
if __name__=="__main__":
    if len(sys.argv)>1:allow(sys.argv[1],int(sys.argv[2]))
    else:main()
