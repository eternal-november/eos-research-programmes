"""Qualified observation delivery boundary; no use of future reads."""
from contextlib import closing
from itertools import product
from pathlib import Path
import sqlite3
from subprocess import run
import sys
from tempfile import TemporaryDirectory
from belief import search
from adaptive_pilot import step
from lag_policy import symbol,action

ROOT=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(ROOT))
from coordinator import plant,open_db

def d2_cut(t,history):
    if t<3:return (1,1,-1)[t]
    first_lost=history[1][0]==2
    if t==3:return -1
    if first_lost:return 1
    return 1 if history[2][0]==1 else -1

def run_native(folder,erased,delay,v=2,plan=None):
    folder.mkdir()
    db=folder/"plant";journal=folder/"coordinator";spare=folder/"side"
    assert plant(db,"start")==plant(spare,"start","side")=="ready"
    # Authored fixture initial condition; source transitions are unchanged.
    with closing(sqlite3.connect(db)) as q,q:q.execute("update plant set p=?,f=?",(v,v))
    only_verifier=[]
    o=plant(db,"observe")
    assert o==[0,0,v,v]
    queue=[o]
    actual=(v,v,0)
    observed={}
    published=2
    issued=[]
    H=5 if plan is None else len(plan)
    for t in range(H):
        if t in (1,2):assert plant(db,"replace",t,3)=="replaced"
        # The source produces state after each effect; the controlled
        # harness exposes only samples old enough for its two-cut delay.
        if t>=delay:
            due=queue[t-delay]
            assert due[0]==t-delay
            if delay==1:published=symbol(due[2:])
            else:observed[due[0]]=tuple(due[2:])
        if plan is not None:cmd=plan[t]
        elif delay==2:cmd=d2_cut(t,observed)
        else:cmd=action(published,issued[-1] if issued else -1)
        issued.append(cmd)
        lease=plant(db,"lease")
        assert lease[0]==t and lease[2]==3
        r=run([sys.executable,"-B",str(ROOT/"coordinator.py"),
               str(journal),str(db),str(t),str(lease[1]),str(cmd),str(int(t==erased)),"direct","1"],
              capture_output=True,text=True)
        assert r.returncode==73 and not r.stdout
        s=plant(db,"observe");assert s[:2]==[t+1,lease[1]]
        queue.append(s)
        actual=step(actual,cmd,t==erased)
        assert actual[:2]==tuple(s[2:])
        only_verifier.append(abs(actual[2]))
        if t==1:assert plant(spare,"apply",0,0,1,0,"direct")==[0,0,-1,1]
    full,effects=plant(db,"evaluate")
    assert tuple(full[:3])==actual and actual[:2]==(0,0)
    assert len(effects)==H
    with closing(open_db(journal)) as q:assert q.execute("select count(*) from replies").fetchone()==(0,)
    assert plant(spare,"observe")[2:]==[0,0]
    return max(only_verifier)

def main():
    assert search(2,1,5,2,12) and not search(2,1,5,2,11)
    assert search(2,1,5,1,4) and not search(2,1,5,1,3)
    for sign in product((1,-1),repeat=2):
        p=(1,*sign)
        assert search(2,1,5,2,100,p)==(p==(1,1,-1))
    assert not search(2,1,5,3,100) and search(2,1,6,3,8)
    with TemporaryDirectory() as d:
        peaks=[run_native(Path(d)/("d2-"+str(e)),e,2) for e in (-1,0,1,2,3,4)]
        earlier=[run_native(Path(d)/("d1-"+str(e)),e,1) for e in (-1,0,1,2,3,4)]
        blind4=[run_native(Path(d)/("blind4-"+str(e)),e,2,v=1,plan=(1,-1,-1,1))
                for e in (-1,0,1,2,3)]
        assert max(peaks)==peaks[3]==12 and max(earlier)==4 and max(blind4)==4
    assert not search(1,1,3,2,100) and search(1,1,4,2,4)
    print("6+6 held-in actuator histories at H=5: sign-only d=1 peak 4; d=2 peak 12")
    print("v=1: d=2 fails three cuts; clipped four-cut fixed schedule 5/5, cap 4")
if __name__=="__main__":main()
