"""A source-known scoped result through the previously audited RIFL index."""
import atexit
from pathlib import Path
from subprocess import Popen,PIPE

class ScopedIndex:
    def __init__(self,key):
        self.client,self.rpc=key[:2]
        self.p=Popen([str(Path(__file__).resolve().with_name('native_rifl'))],
                     text=True,stdin=PIPE,stdout=PIPE)
        atexit.register(self.close)
    def request(self,op,payload=0):
        print(op,self.client,self.rpc,payload,file=self.p.stdin,flush=True)
        out=self.p.stdout.readline().strip()
        assert out
        with open('native-index.calls','a') as f:
            print(op,'exact' if len(out)==12 else out,file=f)
        return out
    def enter(self,action,body):
        if action=='replay-receipt':
            assert body and self.request('recover',body.hex())=='ok'
        elif action=='apply-live':
            assert self.request('lookup')=='fresh'
            assert self.request('lookup')=='pending'
    def consume(self,action,body):
        if not body:return None
        if action=='apply-live':assert self.request('finish',body.hex())=='ok'
        answer=self.request('lookup')
        assert answer==body.hex()
        return bytes.fromhex(answer)
    def close(self):
        self.p.stdin.close()
        assert self.p.wait(timeout=4)==0
        self.p.stdout.close()
