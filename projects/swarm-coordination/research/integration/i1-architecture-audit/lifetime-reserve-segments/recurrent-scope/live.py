"""A one-shot replenishment is not a recurring source contract."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import check_output
from itertools import product
import sqlite3,sys
from recurrence import limits,earn,check_on_finite_bank
from radio_io import Radio

HERE=Path(__file__).resolve().parent
def appoint(path,scope,horizon):
    with sqlite3.connect(path) as c:
        c.execute("begin immediate")
        assert c.execute("select phase from service").fetchone()[0]=="charged"
        c.execute("update service set phase='licensed', scope=?, horizon=?",(scope,int(horizon)))

def run(request,scope,direct):
    with TemporaryDirectory() as t:
        db=Path(t)/"service"
        r=Radio(6)
        try:
            s=r.send("0.125","A","J",b"OO",True)
            assert s[:3]==(1,0,None)
            q=2-2          # earlier physical expense stays recorded
            with sqlite3.connect(db) as c:
                c.execute("create table service(phase text, scope text,horizon int)")
                c.execute("insert into service values('charged','old',0)")
            check_output([sys.executable,"-B",str(HERE/"live.py"),str(db),scope,str(request)])
            with sqlite3.connect(db) as c:phase,mode,horizon=c.execute("select * from service").fetchone()
            assert phase=="licensed"
            q+=earn(1+int(mode in ("once","each")))  # actual new qualified source output
            G=((0,1,-2),(1,0,1+int(mode=="each")))
            if horizon:
                # One attempt followed by its licensed refill, then stop.
                graph=((0,1,-2),(1,2,1+int(mode=="each")))
                num=3
            else:
                graph=G;num=2
            if direct:fit=check_on_finite_bank(num,graph,0,q,2)
            else:
                initial,cap=limits(num,graph,0)
                fit=q>=initial and 2>=cap
            if fit:
                for k in range(1 if horizon else 4):
                    assert q>=2
                    a=r.send(str(2*k+2.125),"A","J",b"RR")
                    assert a[:3]==(1,1,b"RR")
                    q=min(2,q-2+earn(1+int(mode=="each")))
            assert r.send("12","Side","Far",b"G")[:3]==(1,1,b"G")
            return (fit,q,tuple(r.tape))
        finally:r.close()

def main():
    k=0
    for req,m in product((0,1),("none","once","each")):
        a=run(req,m,False)
        assert a==run(req,m,True)
        assert a[0]==bool(m=="each" or req and m=="once")
        if req and m=="once":assert a[1]==1
        k+=2
    print(k,"native post-debit live scope controls; once suffices for one, not for recurrence")
if __name__=="__main__":
    if len(sys.argv)>1:appoint(*sys.argv[1:])
    else:main()
