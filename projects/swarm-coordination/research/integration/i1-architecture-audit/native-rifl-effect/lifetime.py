"""An RPC acknowledgement and an independently owed route receipt are distinct."""
from itertools import product
from pathlib import Path
from subprocess import Popen,PIPE
from tempfile import TemporaryDirectory
import sqlite3,sys
from machine import Frame,Resource,Cave,Brake,TERMINAL,GRANT,OLD,NEW,ROOT,actual
from comparator import Index
sys.path.insert(0,str(ROOT/"input"))
from radio_io import Radio

def trial(path,source,style,final_loss):
    rio=Radio(6)
    route=Popen([str(ROOT/"vda/accepted_extension"),"serve"],stdin=PIPE,stdout=PIPE,text=True)
    def cmd(msg):
        print(msg,file=route.stdin,flush=True)
        heard=route.stdout.readline()
        assert heard
        return tuple(map(int,heard.split()))
    inline=Index()
    two=None
    try:
        m=Resource(path/"writer",source)
        assert cmd("grant")==(1,3,3)
        assert rio.send("2.04","B","Far",b"G")[2]==b"G"
        side=path/"independent-stop"
        assert actual.op(str(side),"start",["side"])=="ready"
        assert actual.op(str(side),"apply",["0","0","1","0","direct"])==[0,0,-1,1]
        # This local RPC addresses the named writer; no added unmodeled
        # network completion was smuggled into the second send window.
        client,rpc=source.source,12
        assert inline.call("lookup",client,rpc,0)=="fresh"
        effect=m.issue(41,OLD)
        assert effect and effect.kind==TERMINAL
        assert inline.call("finish",client,rpc,effect.wire().hex())=="ok"
        assert inline.echo((client,rpc))==effect
        # Before acknowledgement an external still-owed receipt can have
        # its own recorded retaining consumer. If the next publication
        # fails, this producer is independent of the RPC result index.
        box=path/"outbox"
        with sqlite3.connect(box) as c:
            c.execute("create table retained_log(payload blob)")
            c.execute("insert into retained_log values(?)",(effect.wire(),))
            c.execute("create table awaiting (consumer text, scope int, item blob)")
            if style in ("outbox","wrong-holder"):
                c.execute("insert into awaiting values(?,?,?)",
                          ("C" if style=="outbox" else "P",3,effect.wire()))
        drop=rio.send("4.125","J","C",effect.wire(),True)
        assert drop[0]==1 and drop[2] is None
        assert cmd("overlap")==(0,3)
        if style!="held-ack":
            # Same local RIFL client's next read acknowledges the old RPC.
            # This is not asserted to acknowledge any separate route duty.
            assert inline.call("lookup",client,13,12)=="fresh"
            assert inline.call("lookup",client,rpc,12)=="stale"
            assert inline.call("frees",client,rpc,0)=="1"
            # The original native method called the shim freer; reflect
            # the declared log-retention policy in this fixture's durable log.
            with sqlite3.connect(box) as c:c.execute("delete from retained_log")
        inline.stop()
        inline=None
        two=Index()
        authorized=None
        if style=="held-ack":
            # Import the actual durable unacknowledged record. For this
            # case the log and its externally bound lease are stipulated
            # still available over replacement of the volatile index.
            with sqlite3.connect(box) as c:
                payload,=c.execute("select payload from retained_log").fetchone()
            assert two.call("recover",client,rpc,payload.hex())=="ok"
            authorized=two.echo((client,rpc))
        else:
            # Possession of a known evaluator-side result does not let a
            # garbage-collected RPC reference serve it to another observer.
            assert two.call("lookup",client,13,12)=="fresh"
            assert two.call("lookup",client,rpc,12)=="stale"
            with sqlite3.connect(box) as c:
                assert not c.execute("select 1 from retained_log").fetchall()
                row=c.execute("select item from awaiting where consumer='C' and scope=3").fetchone()
            if row:authorized=Frame.from_wire(row[0])
        assert (authorized is not None)==(style in ("held-ack","outbox"))
        note=rio.send("6.375","J","C",authorized.wire(),off=final_loss)[2] if authorized else None
        assert bool(note)==bool(authorized and not final_loss)
        if note:
            assert Frame.from_wire(note).key()==m.key
            assert Frame.from_wire(note)==effect
            assert cmd("release")==(1,)
            with sqlite3.connect(box) as c:c.execute("delete from awaiting where consumer='C' and scope=3")
        assert cmd("overlap")==((1,4) if note else (0,3))
        # Original duty remains physically paid once, even while the
        # dependent overlap cannot yet be authorized.
        phy,past=m.read()
        assert len(past)==1 and past[0][2]==effect.wire()
        assert actual.op(str(side),"evaluate",[])[1]==[(0,0,1,0)]
        return tuple(rio.tape),phy,past,bool(note)
    finally:
        if inline:inline.stop()
        if two:two.stop()
        route.stdin.close()
        assert route.wait(timeout=4)==0
        route.stdout.close()
        rio.close()

if __name__=="__main__":
    rows={}
    for prim,style,loss in product((Cave(),Brake()),("held-ack","outbox","no-outbox","wrong-holder"),(False,True)):
        with TemporaryDirectory() as work:
            rows[prim.source,style,loss]=trial(Path(work),prim,style,loss)
    for s,l in product((7,9),(False,True)):
        assert rows[s,"outbox",l]==rows[s,"held-ack",l]
        assert rows[s,"no-outbox",l]==rows[s,"wrong-holder",l]
    print(len(rows),"consumer-lifetime executions; same-access delayed ACK and bound outbox tie")
    print("Eager ACK alone preserves the actual earlier effect, but not its needed receipt at the route")
