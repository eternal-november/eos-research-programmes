"""Typed harness for a persistent broker and a separately stored source actuator."""
from pathlib import Path
import json,subprocess as sp,sys
ROOT=Path(__file__).resolve().parent

def plant(db,*args):
    p=sp.run([sys.executable,"-B",str(ROOT/"source/plant.py"),str(db),*map(str,args)],
             check=True,capture_output=True,text=True)
    return json.loads(p.stdout)

class Radio:
    def __init__(self,exe,cap):
        self.proc=sp.Popen([exe,str(cap)],stdin=sp.PIPE,stdout=sp.PIPE,text=True)
        self.trace=[]
    def send(self,t,src,dst,payload,lost=False):
        val=payload.hex()
        print(t,src,dst,val,int(lost),file=self.proc.stdin,flush=True)
        q,tx,rx=self.proc.stdout.readline().split()
        self.trace.append((t,src,dst,val,lost,q,int(tx),int(rx)))
        assert q in ("-",val)
        return None if q=="-" else bytes.fromhex(q)
    def close(self):
        self.proc.stdin.close()
        assert self.proc.wait(timeout=4)==0
        self.proc.stdout.close()

