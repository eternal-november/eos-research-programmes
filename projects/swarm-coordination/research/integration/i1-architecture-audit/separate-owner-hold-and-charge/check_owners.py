from pathlib import Path
from subprocess import Popen,run,PIPE
from itertools import product
from tempfile import TemporaryDirectory
import sys,json,sqlite3

R=Path(__file__).resolve().parent
wire={0:"n",2:"b",3:"a"}
expiry={v:k for k,v in wire.items()}

def actor(db,cmd,cut,x=0):
    p=run([sys.executable,"-B",str(R/"authority.py"),str(db),cmd,str(cut),str(x)],
          capture_output=True,text=True,check=True)
    return json.loads(p.stdout)

def policy(seen,charged,cap,deadline):
    until=expiry[seen]
    if until<2:return 0
    if cap>=4+charged:return 2
    if min(deadline,until)>=3:return 3
    return 0

def exact(seen,charged,cap,deadline):
    good=[s for s in (2,3) if s<=min(expiry[seen],deadline)
          and 4+(charged if s==2 else 0)<=cap]
    return min(good,default=0)

def trial(db,until,on_recv,lost,local_load,cap,deadline,permit_update=True):
    assert actor(db,"start",0)==["Far",1,0]
    assert actor(db,"offer",1,until)==["Far",1,until]
    with Popen([str(R/"radio/owners"),str(cap),"0",str(on_recv),
                str(lost),str(local_load),wire[until]],
               stdin=PIPE,stdout=PIPE,text=True) as p:
        A,B,C=(p.stdout.readline().split() for _ in range(3))
        assert A==["O=P","S=Far","I=Base"] and B==["O=J","S=","I=Base"] and C==["O=J","S=Far","I=Base"]
        cue,charged,tx=p.stdout.readline().split()
        assert (cue,int(charged),int(tx))==(wire[until] if not lost else "n",int(bool(until) and not lost),int(bool(until)))
        n=int(charged)*on_recv
        plan=policy(cue,n,cap,deadline)
        assert plan==exact(cue,n,cap,deadline)
        # This pair of source values is into the native effect/environment
        # port only. The plan was computed from delivered authority and
        # the declared charged route without either hidden revision.
        a=actor(db,"rebind" if permit_update else "state",2)
        b=actor(db,"state",3)
        if permit_update:
            assert a==(["Far",1,until] if until else ["J",2,0])
            assert b==(["Far",1,3] if until==3 else ["J",2,until])
        else:assert a==b==["Far",1,until]
        p.stdin.write(f"{plan} {deadline} {a[0]} {b[0]}\n");p.stdin.flush()
        old,new,independent,ref,tx,extra=map(int,p.stdout.readline().split())
        assert p.wait(timeout=4)==0
        failed_local=plan==2 and n+local_load+4>cap
        # Equally informed effect-cut scheduling: actual load is known only
        # when it occurs; fallback is allowed only if no debit was taken.
        required=3 if failed_local and deadline==3 and cue=="a" else 0 if failed_local else plan
        assert (old,new,independent,ref,tx,extra)==(1,required,1,2*failed_local,4*bool(required),local_load), ((until,on_recv,lost,local_load,cap,deadline),cue,charged,a,b,plan,required,(old,new,independent,ref,tx,extra))
        return new
def main():
    with TemporaryDirectory() as d:
        r=Path(d)
        domain=list(product((0,2,3),(0,1),(0,1),(0,1),(4,5),(2,3)))
        counts={0:0,2:0,3:0}
        for i,case in enumerate(domain):
            u,routed,loss,d,c,due=case
            disposition=2 if u>=2 and not loss and routed+d+4<=c else 3 if u==3 and due==3 and not loss else 0
            effect=trial(r/str(i),*case)
            assert effect==disposition
            counts[effect]+=1
        assert counts=={0:76,2:16,3:4}
        for i in (0,1):
            # Same useful plan and same actual service when a long hold
            # prevents a requested hidden rebind versus no rebind at all.
            assert trial(r/f"match-{i}",3,0,0,0,4,2,bool(i))==2
        assert trial(r/"own-charge",2,1,0,0,4,3)==0
        assert trial(r/"long-bridge",3,1,0,0,4,3)==3
        assert trial(r/"actual-debit",3,0,0,1,4,3)==3
    print("One unchanged policy: 20 full-service profiles (16 early, 4 later), 76 contained profiles, five matched witness controls.")
    print("A timely delivered hold can survive a requested rebind; lost or expired proof never authorizes spending.")
    print("A one-byte proof can push four-byte work to the next cut; waiting needs a hold through that cut.")
    print("A new physical debit may force a late retry even with current authority. No charge on refusal; old and separate duties persist.")
    print("Same-information guarded scheduling ties; no native distributed lease or independent-transfer claim.")
if __name__=="__main__":main()
