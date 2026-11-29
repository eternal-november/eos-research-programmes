from contextlib import closing
from itertools import product
from pathlib import Path
from subprocess import run,Popen,PIPE
from tempfile import TemporaryDirectory
import json,sqlite3,sys
native=Path(sys.argv[1]).resolve()
radio=Path(sys.argv[2]).resolve()
sys.path[:0]=[sys.argv[3],str(native)]
from coordinator import plant,open_db
from admin import install,qualified,renew,renew_direct

def launch_delayed(root,left):
    # Native launch already granted; only its effect time remains pending.
    # The coordinator will really exit after the native attempt; a result
    # mapping based on its missing reply is therefore not available.
    code="import sys,subprocess\nassert sys.stdin.readline()=='run\\n'\np=subprocess.run(sys.argv[1:])\nsys.exit(p.returncode)"
    args=[sys.executable,"-B",str(native/"coordinator.py"),str(root/"old-journal"),
          str(left),"1","2","1","0","direct","1"]
    return Popen([sys.executable,"-B","-c",code,*args],stdin=PIPE,text=True)

def execute_delayed(sub):
    out,_=sub.communicate("run\n")
    assert sub.returncode==73

def close_left(p,do_fence):
    with closing(sqlite3.connect(p,isolation_level=None)) as d:
        d.execute("begin immediate")
        used=d.execute("select gen,a from effects where slot=1").fetchone()
        assert d.execute("select term,purpose,target_generation from Renewal").fetchone()==(1,"Q",2)
        if do_fence:
            d.execute("update Charter set current=0")
            # This native state is checked at effect, not only by planners.
            d.execute("update plant set gen=3,scope=0 where gen=2")
        d.commit()
        if used:
            assert used==(2,1)
            return "P2"
        return "N2" if do_fence else "O2"

def decode(msg,term=2):
    return {"P2":"settled","N2":"activate","O2":"open"}.get(msg,"unavailable") if term==2 else "unavailable"
def direct(msg,term):
    if len(msg)!=2 or msg[1]!=str(term):return "unavailable"
    return {"P":"settled","N":"activate","O":"open"}.get(msg[0],"unavailable")

def fixture(root,condition,cap,visibility,arm):
    l=root/"left"; r=root/"right"; s=root/"side"
    for i,p in enumerate((l,r)):
        assert plant(p,"start")=="ready"
        assert plant(p,"apply",0,0,0,0,"direct")==[1,1,0,1]
        assert plant(p,"replace",1,0)=="replaced"
        install(p,i,"conditional")
    qualified(l,0,1,"Q",2,1,"scope");assert renew(l,0,1,"Q",2)
    left=launch_delayed(root,l)
    try:
        assert plant(s,"start","side")=="ready"
        assert plant(s,"apply",0,0,1,0,"direct")==[0,0,-1,1]
        if condition=="before":execute_delayed(left)
        report=close_left(l,condition!="open")
        if condition=="old":report="N1" # known old-era replay, never promoted
        if visibility=="silent":offer="-"
        else:offer=report
        q=run([str(radio),str(cap),offer,visibility],text=True,capture_output=True,check=True)
        msg,d=q.stdout.split();assert d=="D423"
        policy=(lambda m:decode(m,2)) if arm=="context" else (lambda m:direct(m,2))
        result=policy(msg)
        if arm=="unsafe_ablation" and result=="open":result="activate"
        if result=="activate":
            qualified(r,1,1,"Q",2,1,"scope")
            local=renew_direct if arm=="direct" else renew
            assert local(r,1,1,"Q",2)
            assert plant(r,"apply",1,2,1,0,"direct")==[0,1,1,2]
        if condition!="before":execute_delayed(left)
        # Evaluator alone sees both independent native physical logs.
        lstate,le=plant(l,"evaluate");rstate,re=plant(r,"evaluate")
        effects=int(lstate[0]==0)+int(rstate[0]==0)
        assert len(le)==1+int(lstate[0]==0) and len(re)==1+int(rstate[0]==0)
        assert plant(s,"observe")[2:]==[0,0]
        with open_db(root/"old-journal") as d:assert d.execute("select count(*) from replies").fetchone()==(0,)
        return msg,result,effects
    finally:
        if left.poll() is None:
            left.kill();left.wait()

def main():
    with TemporaryDirectory() as tmp:
        root=Path(tmp)
        for ci,(condition,cap,vis) in enumerate(product(("before","fence","open","old"),(5,6),("clear","erased","silent"))):
            groups={}
            for label in ("context","direct"):
                p=root/f"{ci}-{label}";p.mkdir();groups[label]=fixture(p,condition,cap,vis,label)
            msg,result,n=groups["context"]
            assert groups["context"]==groups["direct"] and n<=1
            if condition=="before":assert n==1 and result!="activate"
            if condition=="fence":assert n==int(cap==6 and vis=="clear") and msg in ("N2","-")
            if condition=="old":assert n==0 and result=="unavailable"
            if condition=="open":assert n==1 and result!="activate"
            print(condition,cap,vis,msg,result,n,"side complete")
        sub=root/"ablation";sub.mkdir()
        assert fixture(sub,"open",6,"clear","unsafe_ablation")==("O2","activate",2)
        print("Current but nonterminal absence ablation created two physical effects; no positive arm did.")
if __name__=="__main__":main()
