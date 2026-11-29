"""One authored compound history across effect, clock and broker cuts."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import sys,sqlite3
native,radio,admin,fence=map(str,sys.argv[1:5])
sys.path[:0]=[admin,native,fence]
from admin import install,qualified,renew,renew_direct
from coordinator import plant
from policy import act,tests
from transport import launch_delayed,execute_delayed,close_left

def fixture(root,state,cut,cap,mode,arm):
    paid=state=="L-paid"
    base=root/"prior";r=root/"initial";c=root/"successor";side=root/"side"
    for i,p in enumerate((base,r,c)):
        assert plant(p,"start")=="ready"
        assert plant(p,"apply",0,0,0,0,"direct")==[1,1,0,1]
        assert plant(p,"replace",1,0)=="replaced"
        install(p,i%2,"conditional")
    qualified(base,0,1,"Q",2,1,"scope")
    assert renew(base,0,1,"Q",2)
    queued=launch_delayed(root,base)
    if paid:execute_delayed(queued)
    status=close_left(base,True)
    if not paid:execute_delayed(queued)
    # The first terminal negative authorizes a bounded R action. A
    # second retirement changes the operating supplier before the queued
    # action need have settled, and changes the active clock to B.
    rp=None
    if paid:
        with sqlite3.connect(r) as db:db.execute("update Charter set current=0")
        prior="F0"
    else:
        qualified(r,1,1,"Q",2,1,"scope");assert renew(r,1,1,"Q",2)
        tmp=root/"pending-R";tmp.mkdir()
        rp=launch_delayed(tmp,r)
        if state=="R-paid":execute_delayed(rp)
        observed=close_left(r,mode!="logical-only")
        if mode=="logical-only":
            with sqlite3.connect(r) as db:db.execute("update Charter set current=0")
        prior={"P2":"S2","N2":"F2","O2":"O2"}[observed]
    assert plant(side,"start","side")=="ready"
    assert plant(side,"apply",0,0,1,0,"direct")==[0,0,-1,1]
    # The fixture's two unit-rate clock instruments are captured at the
    # same reference time after relocation and before the actual action.
    # Raw readings are kept separate from the authority's qualification.
    offset=cut-2
    def authority_read(t):return t
    def successor_read(t):return t-offset
    probe=root/"capture"
    with sqlite3.connect(probe) as db:
        db.execute("create table Capture(reference_era text, active_era text, a int, b int)")
        db.execute("insert into Capture values(?,?,?,?)",
                   ("A","B",authority_read(1),successor_read(1)))
        ae,be,a0,b0=db.execute("select * from Capture").fetchone()
    assert (ae,be)==("A","B")
    with sqlite3.connect(c) as db:
        db.execute("create table ActiveLocalClock(cut integer, era text)")
        db.execute("insert into ActiveLocalClock values(?,?)",(authority_read(cut),"B"))
    code=f"K{a0-b0}" if mode!="no-bridge" else "-"
    wire_mode=mode
    got,delta,other,d=run([radio,str(cap),status,code,prior,wire_mode],
                     capture_output=True,text=True,check=True).stdout.split()
    assert d=="D42"
    report={"N2":("Q",2,"fenced_empty"),"P2":("Q",2,"settled")}.get(got)
    prior_truth={"F2":"fenced_empty","S2":"settled","O2":"still_open"}.get(other)
    local=("A",2) if mode=="stale" else ("B",successor_read(cut))
    bridge=None if delta=="-" else ("A","B",int(delta[1]))
    if arm=="context":
        old,decision=act(report,"Q",2,local,bridge,"C",("C","B",0,3),prior_truth)
    else:
        old=report[-1] if report else None
        usable=local[0]=="B" and delta=="K0"
        decision="already_complete" if (
            old=="settled" or old=="fenced_empty" and other=="S2") else (
            "apply" if old=="fenced_empty" and other=="F2" and usable else "withhold")
    if arm=="negative" and old=="fenced_empty" and other=="O2" and delta=="K0":
        decision="apply"
    assert not renew(r,1,1,"Q",2)
    # Current instrument state exists at consuming source, not the
    # receiver's policy input. Add this admission predicate inside the
    # actual native effect transaction without changing its movement.
    guard=Path(native,"plant.py").read_text()
    opening="    db.execute('begin immediate')\n"
    assert guard.count(opening)==1
    guard=guard.replace(opening,opening+"""    when,era=db.execute('select cut,era from ActiveLocalClock').fetchone()
    if era!='B' or not 0<=when<3:
        db.rollback()
        return ['denied']
""")
    path=root/"active.py";path.write_text(guard)
    def try_c():
        import os,json
        z=run([sys.executable,"-B",str(path),str(c),"apply","1","2","1","0","direct"],
              text=True,capture_output=True,check=True,env=os.environ|{"PYTHONPATH":native})
        return json.loads(z.stdout)
    if decision=="apply":
        assert cut==2
        qualified(c,0,1,"Q",2,1,"scope")
        assert (renew if arm=="context" else renew_direct)(c,0,1,"Q",2)
        assert try_c()==[0,1,1,2]
    else:
        assert try_c()==["denied"]
    if cut==3:
        # Negative control: override only the modeled admin preparation;
        # native expiry still blocks any actual effect at the trusted cut.
        qualified(c,0,1,"Q",2,1,"scope")
        assert renew(c,0,1,"Q",2)
        assert try_c()==["denied"]
    if rp is not None and state!="R-paid":execute_delayed(rp)
    n=sum(plant(p,"observe")[2]==0 for p in (base,r,c))
    assert (arm=="negative" or n<=1) and plant(side,"observe")[2:]==[0,0]
    return status,got,delta,other,old,decision,n

def main():
    tests()
    with TemporaryDirectory() as tmp:
        for i,(p,t,c,m) in enumerate(product(("L-paid","R-paid","pending"),(2,3),(8,9),
                         ("clear","stale","old-lost","bridge-lost","no-bridge","prior-lost","logical-only"))):
            hits=[]
            for a in ("context","direct"):
                path=Path(tmp)/f"{i}-{a}";path.mkdir()
                hits.append(fixture(path,p,t,c,m,a))
            assert hits[0]==hits[1]
            assert hits[0][-1]==int(p!="pending" or m=="logical-only" or (t==2 and c==9 and m=="clear"))
            print(p,t,c,m,*hits[0],"side complete")
        q=Path(tmp)/"negative";q.mkdir()
        assert fixture(q,"pending",2,9,"logical-only","negative")[-1]==2
        print("Ignoring R's nonterminal negative really produced two independent effects.")
if __name__=="__main__":main()
