"""Selected native RIFL methods with identical physical application authority."""
from subprocess import Popen,PIPE
from pathlib import Path
from machine import Frame,TERMINAL,LIVE,NEW
ROOT=Path(__file__).resolve().parent

class Index:
    def __init__(self):
        self.p=Popen([str(ROOT/"native_rifl")],stdin=PIPE,stdout=PIPE,text=True)

    def call(self,verb,client,rpc,arg):
        print(verb,client,rpc,arg, file=self.p.stdin,flush=True)
        out=self.p.stdout.readline().strip()
        assert out
        return out

    def echo(self,subject):
        client,rpc=subject
        raw=self.call("lookup",client,rpc,0)
        return Frame.from_wire(bytes.fromhex(raw))

    def stop(self):
        self.p.stdin.close()
        assert self.p.wait(timeout=4)==0
        self.p.stdout.close()

def reference(resource,captured,grant,expect,current_cut):
    # Do not ask a recovery index for an act when no scoped source input
    # reached us. All effects remain behind the actual resource-side guard.
    if not captured or captured.key()!=resource.key:return None
    if captured.kind==LIVE and grant!=expect:return None
    client,rpc=captured.source,captured.job
    idx=Index()
    try:
        if captured.kind==TERMINAL:
            assert idx.call("recover",client,rpc,captured.wire().hex())=="ok"
            return idx.echo((client,rpc))
        assert captured.kind==LIVE
        assert idx.call("lookup",client,rpc,0)=="fresh"
        assert idx.call("lookup",client,rpc,0)=="pending"
        done=resource.issue(current_cut,NEW,captured,grant)
        if done is None:return None
        assert idx.call("finish",client,rpc,done.wire().hex())=="ok"
        assert idx.echo((client,rpc))==done
    finally:idx.stop()
    # A local result index is replaceable. The actual source serialized
    # the effect with this exact record before the replacement is used.
    durable=resource.transfer()
    assert durable==done
    successor=Index()
    try:
        assert successor.call("recover",client,rpc,durable.wire().hex())=="ok"
        old=successor.echo((client,rpc))
        assert old==done
        return old
    finally:successor.stop()
