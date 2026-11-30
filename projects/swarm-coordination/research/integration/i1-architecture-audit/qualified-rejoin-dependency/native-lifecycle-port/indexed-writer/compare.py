from audit import *
from itertools import product
import subprocess
from pathlib import Path

class ModeBench(Bench):
    def __init__(self,n,indexed=False):
        exe=Path(__file__).resolve().parent/'native'
        self.p=subprocess.Popen([str(exe),'4',str(n)]+(['indexed'] if indexed else []),stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,text=True)
        self.snapshot_rows=0

COMMANDS=("bind Bank1 Duty0","off Bank1","on Bank1","bind Bank1 Duty1","reset")
def run(n,commands):
    a,b=ModeBench(n),ModeBench(n,True)
    count=0;writes=0;cells=0;off=[]
    try:
        assert a.snap()==b.snap()
        _,_,_,_,sz=b.call("indexcost")
        seed=int(sz)
        assert seed==n+2
        for op in commands:
            x,y=a.op(op),b.op(op)
            z,w,k,c,s=b.call("indexcost")
            assert z=="index"
            writes+=int(w)
            cells+=int(c)
            assert (x.seq,x.gen,x.wiped,x.queue_wiped,x.events,x.receipts)==(y.seq,y.gen,y.wiped,y.queue_wiped,y.events,y.receipts)
            x_snap,y_snap=a.snap(),b.snap()
            assert x_snap==y_snap
            rows=x_snap[0]
            assert int(s)==sum(map(len,rows.values()))
            assert int(k)==len(set(v for r in rows.values() for v in r))
            for id in ("Bank0","Bank1","Far","P","Q"):
                if id in x_snap[1]:assert a.ledger(id)==b.ledger(id)
            if op.startswith("off") and x.events:
                assert y.row_scans==sum(u=="remove" for u,_,_ in x.events)
                assert y.row_scans<=x.row_scans
                off.append((x.row_scans,y.row_scans))
            count+=1
        return off,count,writes,cells,seed
    finally:a.close();b.close()
def main():
    c=0
    for script in product(COMMANDS,repeat=3):
        _,m,_,_,_=run(4,script);c+=m
    for n in (8,64,256):
        rows,k,w,d,seed=run(n,("queue P Duty1 HHHH","flush 0.0625","bind Bank1 Duty0","off Bank1","on Bank1",
                        "bind Bank1 Duty1","queue Q Duty1 R","flush 0.125",
                        "queue J Independent D","flush 0.25","queue P Duty0 U","reset"))
        print(n,"endpoints; retirement row visits",rows,"index recorded key/entry edits",w,d,"seed entries",seed)
    print(c,"native mutation pairs exactly matched in 125 checked scripts")
if __name__=="__main__":main()
