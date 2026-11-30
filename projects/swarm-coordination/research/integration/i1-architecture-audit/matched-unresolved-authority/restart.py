"""Install the tested recovery scope after an actual matched old-writer exit."""
from contextlib import closing
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from unittest.mock import patch
import sys,json
import common_cause as cc
import debit_scope as ds
import consume_warehouse as wh
import route
from exact_old import db,SCOPE
R=Path(__file__).resolve().parent

def old_work(root,when):
    w=wh.make(False)
    o=w._make_obs(w.agents[0])
    top=wh.sensors(o)[0]
    assert top["has_shelf"]==[1] and top["shelf_requested"]==[0]
    path=root/'old'
    with closing(db(path)) as d:d.execute("insert into grant_record values(?,?)",(SCOPE,0))
    out=run([sys.executable,"-B",str(R/'exact_old.py'),str(path),when],capture_output=True)
    assert out.returncode==(41 if when=="before" else 42)
    assert out.stdout==out.stderr==b''
    return path,w

def read_phase(path):
    with closing(db(path)) as d:
        # Same qualified local source ownership as #1138 and no
        # race with a third writer in this bounded trace. Snapshot
        # read is taken after process exit in the native worker.
        d.execute("begin")
        owed=d.execute("select result from grant_record where occ=?",(SCOPE,)).fetchall()
        exact=d.execute("select result from exact where occ=?",(SCOPE,)).fetchall()
    return owed,exact

def resume(path):
    o=run([sys.executable,"-B",str(R/'exact_old.py'),str(path),"none"],capture_output=True)
    assert o.returncode==0 and not o.stderr
    return json.loads(o.stdout)

def replay(root,when,fault,proof):
    path,w=old_work(root,when)
    owed,exact=read_phase(path)
    assert (owed,exact)==(([(0,)],[]) if when=="before" else ([],[(0,)]))
    live=bool(owed)
    # Control knows only qualified required-delivery support and local
    # observations. Used ledger truth is inside the actual sender port.
    worlds=ds.family("fenced")+ds.family("owed")+ds.family("unknown")
    actual=route.World(fault,"owed" if live else "fenced" if proof else "unknown")
    reports=[]
    def real_read(cap,q,kind):
        owe,done=read_phase(path)
        assert bool(owe)==live and bool(done)!=live
        # The queued material is still in the native broker. Suppression
        # requires proved durable closure, not successful process return.
        c,j=ds.metered(cap,q,kind,proof and bool(done))
        reports.append((c,j))
        if j:assert resume(path)==(["created",0] if live else ["read",0])
        return c, bool(done) or j
    real_read.__wrapped__=real_read
    writer=root/'new'
    with patch.object(wh,'readout',real_read):
        o,cut,face,x=wh.operate(writer,w,worlds,actual,5,True,None)
    assert face[0]==x and cut<=5
    assert wh.settle(writer,o,cut,cut)==(json.dumps(face),cut,0)
    assert read_phase(path)==([],[(0,)])
    assert resume(path)==["read",0]
    c,j,=reports[0]
    assert j== (live or not proof)
    return cut,c,j

def main():
    with patch.object(route,'readout',ds.predict),TemporaryDirectory() as d:
        root=Path(d)
        # Both crash traces have no reply and the same post-blockage
        # local pose. A mistaken pre-debit filter retires a still-live
        # previous send and spends its slot on an unrelated cue.
        a=root/'witness-a';b=root/'witness-b';a.mkdir();b.mkdir()
        p,x=old_work(a,'before');q,y=old_work(b,'after')
        assert route.pose(x)==route.pose(y)
        assert read_phase(p)!=read_phase(q)
        for w in (x,y):
            wh.move(w,0,"LEFT");wh.move(w,0,"FORWARD");wh.move(w,2,"FORWARD")
        assert route.pose(x)==route.pose(y)
        assert ds.metered(5,route.pose(x),"fenced",True)==('1',False)
        assert read_phase(p)==([(0,)],[]) # unsafe shortcut never settles it
        assert cc.scope(5,True,ds.family('owed')+ds.family('fenced'))
        assert not cc.scope(5,False,ds.family('owed')+ds.family('fenced'))
        n=0
        for when,fault,proof in product(("before","after"),("left","right"),(False,True)):
            p=root/f'run-{n}';p.mkdir();replay(p,when,fault,proof);n+=1
    assert n==8
    print("Actual before/after-commit exits give the same no-reply and pose, but different stored old authority.")
    print("Current scope pays pending old work once; exact older settled replies are read, not repeated.")
    print("A native retire-before-debit port needs proved closure; unqualified silence cannot substitute.")
    print("Independent diagnostic and new authorized inspection survive the matched five-cut recovery family.")
if __name__=="__main__":main()
