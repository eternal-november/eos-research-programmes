"""Native broker subprocess bridge."""
import subprocess as sp
from debit import Projector

class Radio:
    def __init__(self,exe,cap):
        self.proc=sp.Popen([exe,str(cap)],stdin=sp.PIPE,stdout=sp.PIPE,text=True)
        self.trace=[]
        self.events=[]
        self.debits=Projector(32,cap)
    def send(self,t,src,dst,payload,lost=False):
        val=payload.hex()
        print(t,src,dst,val,int(lost),file=self.proc.stdin,flush=True)
        sent,received,q,tx,rx=self.proc.stdout.readline().split()
        k=round(32*t)
        assert t==k/32 and sent in ("0","1") and received in ("0","1")
        if sent=="1":self.debits.charge(k,"tx",src,len(payload))
        if received=="1":self.debits.charge(k,"rx",dst,len(payload))
        assert (q!="-")==(received=="1")
        self.events.append((k,"radio",src,dst,val,int(sent),int(received)))
        self.trace.append((t,src,dst,val,lost,q,int(tx),int(rx)))
        assert q in ("-",val)
        return None if q=="-" else bytes.fromhex(q)
    def close(self):
        self.proc.stdin.close()
        assert self.proc.wait(timeout=4)==0
        self.proc.stdout.close()

