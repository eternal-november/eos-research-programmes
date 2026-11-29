from pathlib import Path
from itertools import product
from collections import Counter
from tempfile import TemporaryDirectory
from contextlib import closing
import sys,sqlite3,json,runpy,subprocess
ROOT=Path(sys.argv[1]).resolve()
INITIAL=ROOT/"original"
sys.path.insert(0,str(INITIAL))
import coordinator
# Ordinary controller-side support state before the last cut. Each row retains
# both speeds, gap, and peak; terminal-speed observations cannot replace gap.
STATES=((0,0,2,2),(1,0,-1,1),(0,1,3,3))
A=(0,1,-1)

def available(cmd,scope):
    return cmd==0 or bool(scope&(2 if cmd==1 else 1))

def candidate(obs,scope):
    menu=[]
    for cmd in A:
        if not available(cmd,scope):continue
        possible=[(p,f,g,peak) for p,f,g,peak in STATES if obs is None or p==obs]
        if not possible:continue
        def verify(x):
            p,f,g,peak=x
            # Ordinary observer + robust one-step feedback. No use of
            # source transition code or contextual kernel at this decision.
            u=min(p,int(cmd==1));v=min(f,int(cmd==-1))
            return p==u and f==v and peak<=4 and abs(g+2*(f-p)+u-v)<=4
        if all(verify(x) for x in possible):menu.append(cmd)
    return tuple(menu)

def observer(plant,db,expected,mode,old):
    if mode=="fresh":
        q=coordinator.plant(plant,"observe")
        return q[2] if q[:2]==expected else None
    if mode=="transported":
        # Declared same-source-slot physical sample export. Requires
        # no intervening effect, not preservation of a writer grant.
        return old[2] if old[0]==expected[0] else None
    return None

def trial(root,e,mode,scope,late,finish_crash):
    p,log,side=(root/k for k in ("plant","journal","side"))
    assert coordinator.plant(p,"start")==coordinator.plant(side,"start","side")=="ready"
    def issue(slot,grant,cmd,erased,crash):
        a=subprocess.run([sys.executable,"-B",str(INITIAL/"coordinator.py"),str(log),str(p),
                          *map(str,(slot,grant,cmd,int(erased),"direct",int(crash)))],
                          text=True,capture_output=True)
        assert a.returncode==(73 if crash else 0),a.stderr
        if crash:return None
        return json.loads(a.stdout)
    for t,a in enumerate((1,-1)):issue(t,0,a,t==e,True)
    with closing(coordinator.open_db(log)) as db:
        assert list(db.execute("select * from sent order by slot"))==[(0,0,1),(1,0,-1)]
        assert list(db.execute("select * from replies"))==[]
    raw=coordinator.plant(p,"observe")
    assert coordinator.plant(p,"replace",1,scope)=="replaced"
    # Side uses a separate independently owned action and identical cut.
    assert coordinator.plant(side,"apply",0,0,1,0,"direct")[:2]==[0,0]
    here=coordinator.plant(p,"lease")
    bit=observer(p,log,here[:2],mode,raw)
    acts=candidate(bit,here[2]);stale=False
    if late:
        assert coordinator.plant(p,"replace",2,scope&1)=="replaced"
        if acts:
            assert coordinator.plant(p,"apply",2,here[1],acts[0],0,"direct")==["denied"]
            stale=True
        nxt=coordinator.plant(p,"lease")
        assert here[0]==nxt[0]==2
        here=nxt
        acts=candidate(bit,here[2])
    if acts:
        assert len(acts)==1
        issue(2,here[1],acts[0],False,finish_crash)
        assert coordinator.plant(p,"observe")==[3,here[1],0,0]
        assert coordinator.plant(p,"apply",2,here[1],acts[0],0,"direct")==["denied"]
    # The effect log below is the referee, not part of observer or decision.
    actual,eff=coordinator.plant(p,"evaluate")
    assert sum(r[0]==2 for r in eff)==int(bool(acts))
    if acts:assert actual[:2]==[0,0] and abs(actual[2])<=4
    return bool(acts),stale

def main():
    main_expected=__import__("compare").checked
    assert all(set(candidate(o,g))==set(main_expected(o,g))
               for o,g in product((None,0,1),range(4)))
    C=Counter()
    for e,n,g,l,k in product((-1,0,1),("fresh","lost","retired","transported"),range(4),(False,True),(False,True)):
        with TemporaryDirectory() as tmp:
            done,stale=trial(Path(tmp),e,n,g,l,k)
        C["worlds"]+=1
        C["guaranteed-policy completions"]+=done
        C["completions with lost controller reply"]+=done and k
        C["stale-grant refusals"]+=stale
    orig=json.loads((INITIAL/"EXPECTED.txt").read_text().splitlines()[1])
    assert dict(C)==orig,(C,orig)
    print(json.dumps(C,sort_keys=True))
    print("ordinary observe, scope-check, replan and verify ties the separately owned terminal-stop family")
if __name__=="__main__":main()
