"""R5: independent local consent sources, charged receipts and native marker."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from radio_io import Radio
from owner_io import Local
from consent import init

ROOT=Path(__file__).resolve().parent
SENDS={1408:0,1472:1,1536:0,1664:1}
CUTS=(0,*SENDS,1728,1792,2049)
MARK=1280

def run(mode,offsets,rates,delta,losses,cap,ready=(1,1),direct=False,ack=False):
    with TemporaryDirectory() as t:
        atomic=[Path(t)/str(i) for i in range(2)]
        for i,path in enumerate(atomic):init(path,ready[i],1,0)
        peers=[Local(x,direct) for x in atomic]
        radio=Radio(cap)
        arg=[*offsets,*rates,MARK+delta,1024,1,1]
        p=subprocess.Popen([ROOT/'plant',*map(str,arg)],text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
        evidence=[None,None]
        cue={}
        diagnostics=None
        try:
            for t in CUTS:
                obs=tuple(map(int,p.stdout.readline().split()))
                assert obs[0]==t
                cue[t]=obs[1:]
                tick=f"{t/2048:.12f}"
                if t in SENDS:
                    sender={1408:0,1472:1,1536:1,1664:0}[t] if ack else SENDS[t]
                    recv=1-sender
                    command=("status" if sender==1 else ("retry" if t==1664 else "emit")) if ack else "emit"
                    value=peers[sender].get(command)
                    if value!="-":
                        paid, accepted, data, _, _=radio.send(tick,"AB"[sender],"AB"[recv],value.encode(),t in losses)
                        if data is not None:
                            assert paid and accepted and data==value.encode()
                            if command=="status":
                                peers[recv].get("status-"+value)
                                ready_now=value in "13"
                            else:
                                peers[recv].get("seen-R")
                                ready_now=True
                            if ready_now and evidence[recv] is None:evidence[recv]=t
                if t==1728:
                    diagnostics=radio.send(tick,"Side","B",b"G")
                arm=tuple(int(x.get("act")=="brake") for x in peers)
                assert arm==tuple(int(r and e is not None) for r,e in zip(ready,evidence))
                retain=(1,int(mode=="retain"))
                print(*arm,*retain,file=p.stdin,flush=True)
            end=tuple(map(float,p.stdout.readline().split()))
            assert len(end)==8
            p.stdin.close()
            assert p.wait(timeout=3)==0
            first=(MARK,MARK+delta)
            targets=[-1,-1]; capture=list(first)
            for i,(r,e,c,u) in enumerate(zip(rates,evidence,first,ready)):
                read_when_permitted=(i==1 and mode!="retain")
                if read_when_permitted:capture[i]=-1 if not u or e is None else max(e,c)
                if u and e is not None:targets[i]=max(e,capture[i]+(1024+r-1)//r)
            assert end[:4]==(*capture,*targets)
            if all(x>=0 for x in targets):
                dg=(targets[1]-targets[0])/4096
                assert end[4:]==(min(1.5,1.5+dg),max(1.5,1.5+dg),0,0)
            gap=end[4]>=1.5-1/16 and end[5]<=1.5+1/16
            return end, gap, end[6:]==(0,0),evidence,diagnostics,radio.tape,cue
        finally:
            if p.poll() is None:p.kill();p.wait(timeout=3)
            p.stdout.close()
            radio.close()
            for x in peers:x.close()

def main():
    n=0
    for o,r,d,l in product(((0,0),(600,-1200),(-700,1500)),((2,2),(2,3),(3,2)),(-40,0,40),((),*(tuple([x]) for x in SENDS))):
        a=run("retain",o,r,d,l,3)
        assert a==run("retain",o,r,d,l,3,direct=True)
        assert a[1:3]==(True,True),a
        assert a[4][:3]==(1,1,b"G")
        n+=2
    for loss in ((),(1408,)):
        a=run("retain",(0,1500),(3,2),0,loss,3)
        b=run("read-again",(0,1500),(3,2),0,loss,3)
        assert a[3:6]==b[3:6] # identical notices, duties and native charging
        assert a[1:3]==(True,True) and b[1:3]==(False,True)
        n+=2
    a=run("retain",(0,0),(2,2),0,(1408,1536),3)
    assert a[1:3]==(False,False) and a[4][:3]==(1,1,b"G");n+=1
    a=run("retain",(0,0),(2,2),0,(),2)
    assert a[1:3]==(True,True) and a[4][:3]==(1,0,None);n+=1
    for ready in ((0,0),(0,1),(1,0)):
        a=run("retain",(0,0),(2,2),0,(),3,ready)
        assert a[1:3]==(True,False) and a[4][:3]==(1,1,b"G");n+=1
    for o,r,d,l in product(((0,0),(600,-1200),(-700,1500)),((2,2),(2,3),(3,2)),(-40,0,40),((),*(tuple([x]) for x in SENDS))):
        a=run("retain",o,r,d,l,2,ack=True)
        assert a==run("retain",o,r,d,l,2,direct=True,ack=True)
        assert a[1:3]==(True,True),a
        assert a[4][:3]==(1,1,b"G")
        assert sum(row[1][1] for row in a[5] if row[0].split()[1:3]==["A","B"])==1
        n+=2
    for ready,l in product(((0,0),(0,1),(1,0)),((),*((x,) for x in SENDS))):
        a=run("retain",(0,0),(2,2),0,l,2,ready,ack=True)
        assert a[1:3]==(True,False)
        assert a[4][:3]==(1,1,b"G")
        n+=1
    a=run("retain",(0,0),(2,2),0,(),1,ack=True)
    assert a[1:3]==(True,True) and a[4][:3]==(1,0,None);n+=1
    a=run("retain",(0,0),(2,2),0,(1472,1536),2,ack=True)
    assert a[1:3]==(False,False) and a[4][:3]==(1,0,None);n+=1
    print(n,"joined Box2D and native radio traces including exact local control")
    print("held permissions actually arrive after physical capture; both brake and independent diagnostic complete")
    print("reacquisition after authority misses clearance; extra loss and insufficient shared RX break different duties")
    print("directed one-byte piggyback acknowledgments make two receive bytes sufficient and necessary in this fixed window")
if __name__=="__main__":main()
