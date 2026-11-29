"""Earn the first handoff evidence on one native radio execution."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import Popen, PIPE, run
from collections import Counter
import sys,sqlite3,os,json
native,radio,admin,fence=map(str,sys.argv[1:5])
sys.path[:0]=[admin,native,fence]
from admin import install,qualified,renew,renew_direct
from coordinator import plant
from transport import launch_delayed,execute_delayed,close_left

def fixture(root,initial,cap,cut,condition,arm):
    l,r,c,s=(root/n for n in ("left","repair","current","side"))
    for k,p in enumerate((l,r,c)):
        assert plant(p,"start")=="ready"
        assert plant(p,"apply",0,0,0,0,"direct")==[1,1,0,1]
        assert plant(p,"replace",1,0)=="replaced"
        install(p,k%2,"conditional")
    qualified(l,0,1,"Q",2,1,"scope");assert renew(l,0,1,"Q",2)
    old=launch_delayed(root,l)
    if initial=="L-paid":execute_delayed(old)
    one=close_left(l,True)
    if initial!="L-paid":execute_delayed(old)
    pipe=Popen([radio,str(cap)],stdin=PIPE,stdout=PIPE,text=True,bufsize=1)
    pipe.stdin.write(f"{one} {'lost' if condition=='first-lost' else 'clear'}\n")
    pipe.stdin.flush()
    learned=pipe.stdout.readline().strip()
    assert learned in ("-",one)
    rp=None
    with sqlite3.connect(r) as db:
        db.execute("create table Custody(sender text, request text, current integer, status text)")
        if learned!="-" : db.execute("insert into Custody values('L','Q',2,?)",(learned,))
    if learned=="N2":
        qualified(r,1,1,"Q",2,1,"scope")
        assert renew(r,1,1,"Q",2)
        temp=root/"old-r";temp.mkdir()
        rp=launch_delayed(temp,r)
        if initial=="R-paid":execute_delayed(rp)
        got=close_left(r,True)
        if initial!="R-paid":execute_delayed(rp)
        assert got in ("N2","P2")
        second={"N2":"F2","P2":"S2"}[got]
    else:
        with sqlite3.connect(r) as db:
            assert db.execute("select count(*) from Renewal").fetchone()==(0,)
            db.execute("update Charter set current=0")
            db.execute("update plant set gen=3,scope=0")
        second="F0"
    with sqlite3.connect(r) as db:
        if condition=="archive-lost":db.execute("delete from Custody")
        if condition=="stale-archive":db.execute("update Custody set current=1")
        proof=db.execute("""select status from Custody where sender='L' and request='Q' and current=2""").fetchone()
        # The finite bundled code can express both correctly qualified
        # negative closures, or that L was closed and R actually paid.
        compact=arm!="separate" and proof==("N2",) and second in ("F2","S2")
    send0="-" if compact else one
    send1={"F2":"H0","S2":"H1"}[second] if compact else second
    assert plant(s,"start","side")=="ready"
    assert plant(s,"apply",0,0,1,0,"direct")==[0,0,-1,1]
    # Same fixed-rate capture law as parent, not a datum supplied by
    # the source which compresses the terminal records.
    reference=lambda t:t
    local=lambda t:t-(cut-2)
    assert local(cut)==2
    stamp=f"K{reference(1)-local(1)}"
    stdout,_=pipe.communicate(f"{send0} {send1} {stamp}\n")
    assert pipe.returncode==0
    left,right,clock,d=stdout.split();assert d=="D42"
    # Independent ordinary switch on the joint payload vs direct
    # validation of both projected facts. Both know the same code.
    if arm=="ordinary":
        oldpaid=left=="P2" or (left,right) in (("-","H1"),("N2","S2"))
        authorized=(left,right) in (("-","H0"),("N2","F2"),("N2","F0"))
    else:
        if right in ("H0","H1"):
            assert left=="-"
            left,right="N2",{"H0":"F2","H1":"S2"}[right]
        oldpaid=left=="P2" or left=="N2" and right=="S2"
        authorized=left=="N2" and right in ("F0","F2")
    decision=authorized and not oldpaid and clock=="K0"
    # Scope effect enforcement and independent physical stop are not
    # inferred from the report decoder. Truth cut belongs to this owner.
    with sqlite3.connect(c) as db:
        db.execute("create table ActiveLocalClock(cut integer)")
        db.execute("insert into ActiveLocalClock values(?)",(cut,))
    if decision:
        qualified(c,0,1,"Q",2,1,"scope")
        assert (renew_direct if arm=="ordinary" else renew)(c,0,1,"Q",2)
        raw=Path(native,"plant.py").read_text()
        marker="    db.execute('begin immediate')\n"
        assert raw.count(marker)==1
        calc=raw.replace(marker,marker+"""    cut,=db.execute('select cut from ActiveLocalClock').fetchone()
    if cut not in (0,1,2):
        db.rollback()
        return ['denied']
""")
        gate=root/"active.py";gate.write_text(calc)
        src=run([sys.executable,"-B",str(gate),str(c),"apply","1","2","1","0","direct"],
                text=True,capture_output=True,check=True,env=os.environ|{"PYTHONPATH":native})
        assert json.loads(src.stdout)==[0,1,1,2]
    assert plant(s,"observe")[2:]==[0,0]
    n=sum(plant(p,"observe")[2]==0 for p in (l,r,c))
    assert n==int(initial=="L-paid" or (initial=="R-paid" and learned=="N2") or decision)
    return learned,compact,int(decision),n

def main():
    all_totals=Counter()
    with TemporaryDirectory() as t:
        for i,(initial,effect_time,control,capacity) in enumerate(product(
             ("pending","R-paid","L-paid"),(2,3),
             ("clear","first-lost","archive-lost","stale-archive"),(7,9))):
            cases=[]
            for arm in ("separate","bundle","ordinary"):
                root=Path(t)/f"{i}-{arm}";root.mkdir()
                record=fixture(root,initial,capacity,effect_time,control,arm)
                cases.append(record)
                all_totals[arm,"physical"]+=record[-1]
                all_totals[arm,"new"]+=record[-2]
            assert cases[1]==cases[2]
            assert cases[0][-1]<=cases[1][-1]
            if initial=="pending" and effect_time==2 and capacity==7 and control=="clear":
                assert cases[0][-1]==0 and cases[1][-1]==1
            if control!="clear":assert cases[0]==cases[1]
            print(initial,effect_time,control,capacity,*cases,"side complete")
    print(sorted(all_totals.items()))
if __name__=="__main__":main()
