"""Check source-issued debit/receipt projection, not availability inferred from totals."""
import subprocess as sp
import sys
from collections import defaultdict
from itertools import product
from pathlib import Path

SCALE=16
CAP=6
class Projector:
    def __init__(self, span=SCALE, cap=CAP):
        self.span,self.cap=span,cap
        self.charges=defaultdict(list)
        self.trace=[]
    def charge(self,t,role,actor,n):
        k=(role,actor)
        self.charges[k].append((t,n))
        assert sum(v for c,v in self.charges[k] if c>=t-self.span)<=self.cap
        self.trace.append((t,role,actor,n))

def run(exe,requests):
    assert all(t<next_cut for (t,*_), (next_cut,*more) in zip(requests,requests[1:]))
    source="".join(f"{t/SCALE:.4f} {a} {b} {payload.hex()} {lost}\n" for t,a,b,payload,lost in requests)
    rows=sp.run([exe,str(CAP)],input=source,text=True,capture_output=True,check=True).stdout.splitlines()
    assert len(rows)==len(requests)
    p=Projector()
    results=[]
    direct=defaultdict(list)
    for (t,a,b,payload,lost),row in zip(requests,rows):
        tx,rx,cb,st,rt=row.split()
        tx,rx,st,rt=map(int,(tx,rx,st,rt))
        size=len(payload)
        planned_tx=sum(m for c,m in direct['tx',a] if c>=t-SCALE)
        planned_rx=sum(m for c,m in direct['rx',b] if c>=t-SCALE)
        assert tx==(planned_tx+size<=CAP)
        assert rx==(tx and not lost and planned_rx+size<=CAP)
        if tx:
            p.charge(t,'tx',a,size)
            direct['tx',a].append((t,size))
        if rx:
            p.charge(t,'rx',b,size)
            direct['rx',b].append((t,size))
        assert cb==(payload.hex() if rx else "-")
        results.append((tx,rx,cb,st,rt))
    return results,p.trace

def main(exe):
    # Same cut, packet, old cumulative counter and new cumulative counter.
    # In the first run two bytes expire and two new bytes really post.
    # In the other no debit occurs. Both callbacks are absent.
    mixed=[]
    for prefix in (16,18):
        h=[(prefix,"P","Base",b"aa",0),(20,"P","Far",b"bbbb",0),
           (33,"P","Private",b"cc",1)]
        r,q=run(exe,h)
        mixed.append((r[-1],q))
        assert r[1][-2]==6
    assert mixed[0][0]==(1,0,"-",6,0)
    assert mixed[1][0]==(0,0,"-",6,0)
    print("Identical raw departure/arrival counters and absent callback, with debit in only one history")

    n=0
    for delta,previous,size,lost,shared in product((1,15,16,17),(2,5,6),(1,2),(0,1),(False,True)):
        requests=[(16,"P","Far",b"x"*previous,0),
                  (16+delta,"P" if shared else "J","Far",b"n"*size,lost)]
        r,charges=run(exe,requests)
        assert sum(k[0]==16+delta and k[1]=="tx" for k in charges)==r[1][0]
        assert sum(k[0]==16+delta and k[1]=="rx" for k in charges)==r[1][1]
        n+=1
    print(f"{n} pinned native cases: explicit charges agree with strict rolling-window observer")
    for gap,want in ((15,0),(16,0),(17,1)):
        r,_=run(exe,[(16,"P","Far",b"p"*5,0),(16+gap,"J","Far",b"IR",0)])
        assert r[-1][:2]==(1,want)
    print("Five plus two: rejection inside and at exact expiry, acceptance on the next fractional cut")
if __name__=="__main__":main(str(Path(sys.argv[1]).resolve()))
