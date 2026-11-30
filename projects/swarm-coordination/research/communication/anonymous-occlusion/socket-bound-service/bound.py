"""Opaque body at a real simulated dock; typed authority scope is separate."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import check_output,run
import sqlite3,sys
from radio_io import Radio

HERE=Path(__file__).resolve().parent
def schema(path,transferable):
    with sqlite3.connect(path) as c:
        c.executescript("create table contract(epoch integer, carrier text, movable integer);"
                        "create table durable(job text primary key, receipt text);"
                        "create table effect(body int, version int, method text);")
        c.execute("insert into contract values (0,'named',?)",(transferable,))

def switch(path,qualification):
    with sqlite3.connect(path) as c:
        c.execute("begin immediate")
        e,b,m=c.execute("select * from contract").fetchone()
        assert (e,b)==(0,"named")
        if m and qualification=="latched":
            c.execute("update contract set epoch=1, carrier='port'")
            return "changed"
        return "refused"

def effect(path,method,proof,body,loaded,direct):
    with sqlite3.connect(path) as c:
        c.execute("begin immediate")
        # An exact historical receipt is an audit of the original event,
        # not a new grant. Caller is already approved for this query.
        current=c.execute("select receipt from durable where job='J'").fetchone()
        if current:return "old:"+current[0]
        epoch,scope,_=c.execute("select * from contract").fetchone()
        if direct:
            ok=proof==epoch and ((method=="named" and scope=="named" and body==0)
                                   or (method=="port" and scope=="port" and loaded))
        else:
            guards={"named":body==0,"port":loaded}
            ok=(proof,method)==(epoch,scope) and guards[method]
        if not ok:return "denied"
        receipt="named-A" if method=="named" else "qualified-port"
        c.execute("insert into effect values (?,?,?)",(body,epoch,method))
        c.execute("insert into durable values ('J',?)",(receipt,))
        return receipt

def trial(swapped,movable,pre,request,direct,loaded=True,withdraw=False):
    body,seen,final,l,r=check_output([HERE/'plant',str(swapped),str(int(loaded)),str(int(withdraw))],text=True).split()
    final=bool(int(final))
    assert bool(int(seen))==loaded
    loaded=bool(int(seen))
    body=int(body)
    with TemporaryDirectory() as t:
        p=Path(t)/"source"
        schema(p,movable)
        if pre:
            assert effect(p,"named",0,0,False,direct)=="named-A"
        changed=check_output([sys.executable,"-B",__file__,str(p),
                              "latched" if request and loaded else "none"],text=True).strip()
        rf=Radio(6)
        try:
            z=rf.send("0.25","A","J",b"O") # old stamped proposal arrives after fence
            assert z[:3]==(1,1,b"O")
            response=effect(p,"named",0,0,False,direct) if changed=="changed" else "not dispatched: unnamed"
            report=effect(p,"port",1,body,final,direct) if changed=="changed" else "owed-or-existing"
            assert rf.send("0.625","Side","Far",b"G")[:3]==(1,1,b"G")
            with sqlite3.connect(p) as c:
                ledger=tuple(c.execute("select * from effect"))
            return (l,r),changed,response,report,ledger,tuple(rf.tape)
        finally:rf.close()

def main():
    n=0
    for swap,m,p,requested,latch,w in product(range(2),repeat=6):
        a=trial(swap,m,p,requested,False,bool(latch),bool(w))
        assert a==trial(swap,m,p,requested,True,bool(latch),bool(w));n+=2
        assert a[0]==("left","right")
        installed=(m and requested and latch)
        assert (a[1]=="changed")==bool(installed)
        if installed:
            assert a[2]==("old:named-A" if p else "denied")
            assert a[3]==("old:named-A" if p else "denied" if w else "qualified-port")
        assert len(a[4])==int(bool(p or (installed and not w)))
        if installed and not p and not w:
            assert a[4][0][0]==int(not swap)
    print(n,"same-view native paths; physical slot settlement under explicit rebind only")
if __name__=="__main__":
    if len(sys.argv)>1:print(switch(*sys.argv[1:]))
    else:main()
