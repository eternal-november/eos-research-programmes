"""Compare the whole conjunction with a real deadline-governed rebind duty."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import Popen,run,PIPE
from itertools import product
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from threading import Barrier
import sys,json
from full_floor import R,Config,old_transition
from check_owners import exact,wire,expiry
import restart as old

def call(script,*x):
    r=run([sys.executable,"-B",str(R/script),*map(str,x)],capture_output=True,text=True)
    if r.returncode in (73,74):assert not r.stdout and not r.stderr;return r.returncode
    assert not r.returncode,r.stderr
    return json.loads(r.stdout)

def trial(root,w,prefer,bound,crash,rebind_due,deliberately_unreserved=False):
    # Sound admission uses the intersection of duties, not S's deadline alone.
    latest=min(w.due,rebind_due)-bound
    if deliberately_unreserved:latest=2
    early=prefer and latest>=2
    path,_=old.old_work(root,"after" if w.old=="history" else "before")
    pending,_=old.read_phase(path)
    a=root/"owner";z=root/"app"
    def owner(op,c,n=0):return call("authority_cascade.py",a,op,c,n,path,z)
    def writer(op,c=0,x=0,y=0):return call("sealed_writer.py",z,op,c,x,y)
    assert owner("start",0)==["Far",1,0] and writer("start")=="started"
    if early:assert owner("reserve",1,min(w.expiry,rebind_due))==["Far",1,min(w.expiry,rebind_due)]
    with Popen([str(R/"radio/release"),str(w.cap),"0",str(w.shared),str(w.lost),
                "0",str(int(bool(pending))),str(int(w.old=="pending-loss")),str(int(early))],
               stdin=PIPE,stdout=PIPE,text=True) as p:
        for expected in (["O=P","S=Far","I=Base"],["O=J","S=","I=Base"],["O=J","S=Far","I=Base"]):
            assert p.stdout.readline().split()==expected
        p.stdin.write((wire[min(w.expiry,rebind_due)] if early else "n")+"\n");p.stdin.flush()
        got,_,_=map(int,p.stdout.readline().split())
        assert got==int(w.old=="pending-ok")
        state=old_transition(path,got)
        permitted=state!="owed" and latest>=2
        offer=owner("activate" if early else "offer",1,0 if early or not permitted else min(w.expiry,rebind_due))
        assert offer==["Far",1,min(w.expiry,rebind_due) if permitted else 0]
        p.stdin.write(f"{'n' if early else wire[offer[2]]} {int(permitted)}\n");p.stdin.flush()
        signal,spent,_=p.stdout.readline().split()
        assert signal==(wire[offer[2]] if not w.lost else "n")
        assert int(spent)==int(w.old=="pending-ok")+int(not early and w.shared and signal!="n")
        end=min(latest,expiry[signal]-bound)
        # The negative control omits the known application tail.
        plan=exact(signal,int(spent),w.cap,end)
        assert plan in (0,2)
        changed=owner("rebind",2)
        no_fence=owner("release",2)
        assert no_fence==["not sealed",changed[0]]
        p.stdin.write(f"{plan} {w.due} {changed[0]} {changed[0]}\n");p.stdin.flush()
        o,s,i,ref,tx,extra=map(int,p.stdout.readline().split())
        assert (o,s,i,ref,tx,extra)==(1,plan,1,0,4*bool(plan),0)
        now=2
        applied=0
        if s:
            assert writer("arrived",s,expiry[signal],w.due)=="retained"
            assert writer(crash,s)==(73 if crash=="before" else 74)
            # Inspect actual outcome rather than relying on the lost worker reply.
            found=writer("state")
            if found=="owed" and s+1<=rebind_due:
                now=s+1
                assert writer("normal",now)==["written","work",now]
                found=writer("state")
            if found!="owed":
                assert found==["read","work",now]
                applied=now
        fence=writer("fence",now)
        assert fence==(["sealed paid","work",applied] if applied else "sealed owed")
        proof=owner("release",now)
        assert proof==["J",2,now] and now<=rebind_due
        # Native endpoint really changes at the chosen cut, retaining its
        # physical ledger; no credit for a database intent write alone.
        p.stdin.write(f"{now}\n");p.stdin.flush()
        assert p.stdout.readline().split()==[str(now),"J"] and not p.wait(timeout=4)
    if s:
        assert writer("normal",now+1)==(["read","work",applied] if applied else "sealed owed")
    return state!='owed',applied,now,s

def races():
    # Local apply and sealing transactions contend at the same cut. Both
    # possible durable serializations are safe; this isn't a timing benchmark.
    with TemporaryDirectory() as td,ThreadPoolExecutor(2) as pool:
        root=Path(td)
        for i in range(8):
            path=root/str(i)
            assert call("sealed_writer.py",path,"start",0,0,0)=="started"
            assert call("sealed_writer.py",path,"arrived",2,3,3)=="retained"
            start=Barrier(2)
            def request(op,when):
                start.wait()
                return call("sealed_writer.py",path,op,when,0,0)
            fresh=pool.submit(request,"normal",2)
            seal=pool.submit(request,"fence",2)
            s=seal.result()
            if s=="sealed owed":
                assert fresh.result()=="sealed owed"
                assert call("sealed_writer.py",path,"normal",3,0,0)=="sealed owed"
            else:
                assert s==["sealed paid","work",2] and fresh.result()==["written","work",2]
                assert call("sealed_writer.py",path,"normal",3,0,0)==["read","work",2]

def main():
    races()
    count=Counter()
    with TemporaryDirectory() as t:
        root=Path(t)
        wcases=product(("history","pending-ok","pending-loss"),(0,1),(0,1),(4,5),("after","before"))
        for j,(a,shared,lost,cap,crash) in enumerate(wcases):
            w=Config(a,3,shared,lost,cap,3)
            for early,tr in product((0,1),(2,3)):
                q=root/f"{j}-{early}-{tr}";q.mkdir()
                A,S,Rcut,arrival=trial(q,w,early,1,crash,tr)
                assert Rcut<=tr
                count[early,tr]+=bool(S)
                assert A==(a!='pending-loss')
                if tr==2:assert not S and not arrival
        assert count=={(0,2):0,(1,2):0,(0,3):8,(1,3):12},count
        w=Config("history",3,0,0,4,3)
        for j,crash in enumerate(("after","before")):
            p=root/f"tight-{j}";p.mkdir()
            # Same visible inputs, two lost reply classes. An unreserved
            # early send can win after but is not a robust promise.
            a,s,c,k=trial(p,w,True,0,crash,2,True)
            assert a and k==c==2 and bool(s)==(crash=="after")
    print("All 192 composed traces reconcile and perform the compulsory native rebind by its deadline.")
    print("At cut three, fixed early conditional offers serve 12 of 48 full floors, versus eight for post-settlement offers.")
    print("At cut two, no full floor is guaranteed across both crash points; actual after-commit may still finish then.")
    print("A source-sealed old path authorizes release; loss of a reply alone does not. Earlier duties still run.")
    print("Eight actual local apply-versus-seal races preserve the lawful serialization and exact historical read.")
if __name__=="__main__":main()
