"""A broader legal amount query needs its missing source certificate."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import check_output
from itertools import product
import sqlite3,sys
from frontier import summary,project,projected_value,val,simulate
from live import earn
from radio_io import Radio
HERE=Path(__file__).resolve().parent
DEB={0,1,2};CRE={3}
BASE={0:1,1:1,2:1,3:2}
WORDS=((0,2,3,1),(1,2,3,0))
FULL=[summary((w,),DEB,CRE) for w in WORDS]
ARCHIVES=[project(t,{2},BASE) for t in FULL]

def revise(db,useful,retain):
    with sqlite3.connect(db) as c:
        c.execute("begin immediate")
        c.execute("update scope set allowed=1, size=?, supplier=?, generation=1",(useful,retain))

def current(db):
    with sqlite3.connect(db) as c:return c.execute("select * from scope").fetchone()

def check_live(archive,size,witness,method):
    if method=="direct":
        worlds=range(2) if witness is None else (witness,)
        results=[simulate(WORDS[j],DEB,{**BASE,0:size},2,2) for j in worlds]
        return all(x is not None for x in results)
    if witness is not None:
        return projected_value(project(FULL[witness],{0,2},BASE),DEB,CRE,BASE,{0:size},2,2) is not None
    try:
        projected_value(archive,DEB,CRE,BASE,{0:size},2,2)
    except ValueError:return False
    raise AssertionError("unqualified expansion unexpectedly permitted")

def exercise(world,size,source,method):
    assert ARCHIVES[0]==ARCHIVES[1]
    stage=ARCHIVES[world]   # independent records have become indistinguishable
    with TemporaryDirectory() as td:
        db=Path(td)/"scope"
        with sqlite3.connect(db) as c:
            c.execute("create table scope(allowed int,size int,supplier int,generation int)")
            c.execute("insert into scope values (0,1,0,0)")
        r=Radio(8)
        try:
            # The old bound report must still arrive at distinct wholly
            # separate sender/receiver accounts.
            assert r.send("0.125","Side","Far",b"G")[:3]==(1,1,b"G")
            check_output([sys.executable,"-B",str(HERE/"broaden.py"),str(db),str(size),str(source)])
            active,n,q,generation=current(db)
            assert active and generation==1
            witness=world if q else None
            # At size one there is an equal old query; the new source row
            # need not be used unless it actually requests a new amount.
            ok=True if n==1 else check_live(stage,n,witness,method)
            if ok:
                cash=2
                for j,i in enumerate(WORDS[world],2):
                    assert current(db)==(active,n,q,generation)
                    if i in DEB:
                        data=b"A"*n if i==0 else b"B" if i==1 else b"C"
                        assert len(data)<=cash
                        raw=r.send(str(j/8),"ABC"[i],"J",data)
                        assert raw[:3]==(1,1,data);cash-=len(data)
                    else:cash=min(2,cash+earn())
            else:cash=2
            return ok,cash,tuple(r.tape)
        finally:r.close()

def main():
    n=0
    for w,s,f in product(range(2),(1,2),range(2)):
        a=exercise(w,s,f,"projected")
        assert a==exercise(w,s,f,"direct")
        assert a[0]==bool(s==1 or w==1 and f)
        n+=2
    print(n,"native late scope-widening controls; old bounded archives coincide")
    print("at the expanded amount one source fits only after the missing order witness is requalified")
if __name__=="__main__":
    if len(sys.argv)>1:revise(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
    else:main()
