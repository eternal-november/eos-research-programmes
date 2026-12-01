"""Separate role endpoint: installer supplies one local book and expected neighbor keys."""
import sys,json
from pathlib import Path
from contextlib import contextmanager
from subprocess import Popen,PIPE
from dataclasses import asdict
import numpy as np
sys.path.insert(0,str(Path(sys.argv[1]).resolve()/'src'))
from constrained_omrs import ControllerConfig
from roles import Book,Role,Error
HERE=Path(__file__).resolve()

def serve():
    b=json.loads(sys.stdin.readline())
    b['gains']=ControllerConfig(**b['gains'])
    node=Role(Book(**b))
    vals=None
    for line in sys.stdin:
        op,k,*args=json.loads(line)
        if op=='stage':
            pos,=args
            vals,err=node.measure(k,{int(j):tuple(np.asarray(x) for x in entry)
                                      for j,entry in pos.items()})
            ans=asdict(err)
        elif op=='dispatch':
            expected,buf=args
            assert vals is not None
            u,hold=node.apply(k,vals,{int(j):x for j,x in expected.items()},
                        {int(j):Error(**x) for j,x in buf.items()})
            vals=None
            ans=(u.tolist(),hold)
        else:raise ValueError(op)
        print(json.dumps(ans),flush=True)

class ProcessRole(Role):
    def __init__(self,b,h):
        super().__init__(b)
        self.handle=h
    def rpc(self,row):
        print(json.dumps(row),file=self.handle.stdin,flush=True)
        x=self.handle.stdout.readline()
        if not x:raise RuntimeError('role stopped')
        return json.loads(x)
    def measure(self,tick,obs):
        v=self.rpc(['stage',tick,{int(j):tuple(x.tolist() for x in packet)
                                for j,packet in obs.items()}])
        return None,Error(**v)
    def apply(self,tick,vals,expected,receipts,method='scoped'):
        assert method=='scoped' and vals is None
        x,h=self.rpc(['dispatch',tick,expected,{j:asdict(e) for j,e in receipts.items()}])
        return np.asarray(x),tuple(h)

@contextmanager
def spawned(book,root):
    with Popen([sys.executable,'-B',str(HERE),str(root)],
               stdin=PIPE,stdout=PIPE,text=True) as p:
        print(json.dumps(asdict(book)),file=p.stdin,flush=True)
        try:yield ProcessRole(book,p)
        finally:
            p.stdin.close()
            assert p.wait(timeout=4)==0
            p.stdout.close()
if __name__=='__main__':serve()
