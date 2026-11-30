"""Join an independent receipt worker's crash cuts to native costs and motion."""
from subprocess import Popen,PIPE,run as spawn
from tempfile import TemporaryDirectory
from pathlib import Path
import sys
from radio_io import Radio
from owner_io import Local
from consent import init

D=Path(__file__).resolve().parent
WORKER=[sys.executable,"-B",str(D/"receipt_worker.py")]
CUTS=(0,1408,1472,1536,1664,1728,1792,2049)
def paired(mode,policy,variant="separate",direct=False,offset=0):
    with TemporaryDirectory() as td:
        d=Path(td)
        for i in range(2):init(d/str(i),1,1,0)
        peers=[Local(d/str(i),direct) for i in range(2)]
        auth=d/"B-owned-receipt"
        def worker(verb,*args,code=0):
            proc=spawn([*WORKER,verb,str(auth),*map(str,args)],capture_output=True,text=True)
            assert proc.returncode==code,(proc.returncode,proc.stderr)
            return proc.stdout.strip()
        worker("init")
        def known():return worker("seen")=="1"
        radio=Radio(2)
        steps=[0,offset,2,2,1280,1024,1,1]
        p=Popen([str(D/"plant"),*map(str,steps)],text=True,stdin=PIPE,stdout=PIPE)
        event=[]; branch=None; sibling=None; secondary=None; guard=None; rx_pre=None; old=None
        def transmit(t,src,dst,data,erased=False,target=None):
            return radio.send(f"{t/2048:.12f}",src,dst,data,erased,target)
        try:
            for t in CUTS:
                obs=tuple(map(int,p.stdout.readline().split()))
                assert obs[0]==t
                if t==1408:
                    z=transmit(t,"A","B",b"R",mode=="loss")
                    assert z[0]==1
                    if z[2]:
                        assert z[:3]==(1,1,b"R")
                        c={"before":71,"after":72,"withdraw":71,"no-license":71}[mode]
                        worker("save","B",1,"R","after" if c==72 else "before",code=c)
                    # An independently owed packet already uses P in the
                    # no-debit arm; this fact is not leaked through A's link.
                    if mode=="loss":
                        assert transmit(1440,"Far","Private",b"J")[:3]==(1,1,b"J")
                if t in (1472,1536):
                    assert peers[1].get("emit")=="R"
                    z=transmit(t,"B","A",b"1")  # truthful readiness, never arrival status
                    assert z[:3]==(1,1,b"1")
                    assert peers[0].get("seen-R")=="read"
                if t==1664:
                    rx_pre=(radio.rx_local("B"),radio.rx_local("Private"))
                    old=known()
                    live=mode not in ("after","no-license")
                    # A current receiver delegation is installed separately
                    # after the failed old writer, not inferred from debit.
                    worker("rebind",2,int(live))
                    v,live=map(int,worker("grant","Private").split())
                    if policy=="ledger":
                        if direct: # native receiver selection, same information
                            choices=[(j,n) for j,n in zip(("B","Private"),rx_pre)
                                     if n+2<=2 and (j=="B" or old or live)]
                            branch=choices[0][0] if choices else "B" # physical fallback, no guarantee
                        else:
                            branch="Private" if rx_pre[0]+2>2 and rx_pre[1]+2<=2 and (old or live) else "B"
                    else:
                        branch="Private" if old else "B"
                    bank="B" if variant=="alias" else branch
                    # An independent authority source changes after proposal.
                    if mode=="withdraw":
                        worker("rebind",3,0)
                    z=transmit(t,"A","B",b"R",target=bank)
                    assert z[0]==1 and z[0:3]==(1,1,b"R")
                    guard=worker("save",bank,1 if bank=="B" else v,"R","none")
                    event.append((z,guard))
                if t==1728:
                    sibling=transmit(t,"Side","B",b"G")[:3]
                    secondary=transmit(1760,"C","Private",b"W")[:3]
                # Neither process learns the peer's reserved receiver or charge.
                print(int(peers[0].get("act")=="brake"),int(known()),1,1,file=p.stdin,flush=True)
            end=tuple(map(float,p.stdout.readline().split()))
            p.stdin.close()
            assert p.wait(timeout=3)==0
            assert end[:2]==(1280,1280)
            stop=end[6:]==(0,0)
            gap=end[4]>=1.5-1/16 and end[5]<=1.5+1/16
            seen_by_a=[]
            for row,(tx,_,msg,paid,_) in radio.tape:
                t,src,dst,data,*_=row.split()
                if src=="A":seen_by_a.append((t,"send",dst,data,tx,paid))
                if dst=="A" and msg is not None:seen_by_a.append((t,"read",src,msg))
            return (stop,gap,sibling,secondary,branch,rx_pre,old,guard,end,seen_by_a,event,radio.tape)
        finally:
            if p.poll() is None:p.kill();p.wait(timeout=3)
            p.stdout.close();radio.close()
            for q in peers:q.close()

def main():
    N=0
    for offset in (0,1500,-1300):
        positives=[]
        for mode in ("loss","before","after"):
            u=paired(mode,"ledger",offset=offset)
            assert u==paired(mode,"ledger",direct=True,offset=offset)
            assert u[:4]==(True,True,(1,1,b"G"),(1,1,b"W")),u
            assert u[4:7]=={"loss":("B",(0,1),False),"before":("Private",(1,0),False),"after":("Private",(1,0),True)}[mode]
            assert u[7]==("denied" if mode=="after" else "durable")
            positives.append(u)
            N+=2
        assert positives[0][9]==positives[1][9]==positives[2][9]
        for mode in ("loss","before","after"):
            u=paired(mode,"journal",offset=offset)
            assert u[:2]==(True,True) and u[2][1]==int(mode!="before") and u[3][1]==1
            N+=1
        q=paired("before","ledger","alias",offset=offset)
        assert q[:2]==(True,True) and q[2][1]==0 and q[3][1]==1 and q[4]=="Private"
        q=paired("withdraw","ledger",offset=offset)
        assert q[:4]==(False,False,(1,1,b"G"),(1,1,b"W")) and q[7]=="denied"
        q=paired("no-license","ledger",offset=offset)
        assert q[:2]==(True,True) and q[2][1]==0 and q[3][1]==1
        N+=3
    print(N,"native joined trials across true receipt writer exits, matched direct, alias, and late authority")
    print("credit and receipt separate: same recovered empty journal, opposite receiver needed")
    print("distinct ingress and current scoped write power preserve both independent reports; a late loss is not safe")
if __name__=="__main__":main()
