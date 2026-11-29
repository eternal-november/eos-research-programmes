"""Prior selected native RIFL rendezvous, separately bound receiver rights."""
from collections import defaultdict
from pathlib import Path
from subprocess import Popen,PIPE
import os
from stock import encode,decode

class ReceiptCache:
    """Raw scope data is never inferred from cache hit, including after handoff."""
    def __init__(self):
        self.worker=Popen([os.environ['RIFL_WIRE']],stdin=PIPE,stdout=PIPE,text=True)
        self.current={}
        self.request_count=0
    def call(self,*q):
        self.request_count+=1
        print(*q,file=self.worker.stdin,flush=True)
        return self.worker.stdout.readline().strip()
    def use(self,authority,q,row):
        assert row is not None and row.query==q
        addr=(authority.name,authority.epoch)
        # Each receiver incarnation owns a distinct native sequence and
        # finite id assignment. This adapter does not transfer a grant.
        seq=self.current.setdefault(addr,len(self.current)+1)
        expected=tuple(row.payload)
        assert len(expected) in (3,4)
        id_=91
        def lookup():
            seen,res=map(int,self.call('request',seq,id_,0).split())
            return (bool(seen and res),tuple(decode(res)[:len(expected)]) if res else None)
        hit,v=lookup()
        if not hit:
            data=encode(list(expected)+[0]*(4-len(expected)))
            assert self.call('finish',seq,id_,data)=='ok'
        else:assert v==expected
        recovered=lookup()
        assert recovered==(True,expected)
        return recovered[1]
    def close(self):
        self.worker.stdin.close()
        assert self.worker.wait(timeout=10)==0
        self.worker.stdout.close()
