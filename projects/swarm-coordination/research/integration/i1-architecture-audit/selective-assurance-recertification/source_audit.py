from collections import defaultdict
from contextlib import closing
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import sqlite3
import subprocess
import sys

ROOT=Path(sys.argv[1]).resolve()
ADAPTER=Path(sys.argv[2]).resolve()
sys.path[:0]=[str(ROOT),str(ADAPTER)]
from coordinator import open_db,plant
from gate import audit
from capture import bind

A=(1,1,-1,-1)
CASES=tuple(w for n in range(3) for w in combinations(range(4),n))

def external(name,*args,code=0):
    p=subprocess.run([sys.executable,"-B",str(ROOT/name),*map(str,args)],
                     capture_output=True,text=True,check=False)
    assert p.returncode==code,(name,p.stderr)
    if code:return p.stdout
    return json.loads(p.stdout)

def run_one(case,root):
    p,c,side=(root/key for key in ("actuator","controller","other-actuator"))
    assert plant(p,"start")==plant(side,"start","side")=="ready"
    with closing(sqlite3.connect(p)) as db,db:
        db.execute("create table history_scope(principal,incarnation,slot,epoch,action)")
        db.execute("insert into history_scope values ('reader','A.0',0,0,1)")
        db.execute("create table terminal_scope(principal,incarnation)")
        db.execute("insert into terminal_scope values ('reader','A.0')")
    tape=[];side_reply=None
    for t,action in enumerate(A):
        expected_gen=min(t,2)
        if t in (1,2):
            assert plant(p,"replace",t,3)=="replaced"
        stdout=external("coordinator.py",c,p,t,expected_gen,action,int(t in case),"direct",int(t<3),code=73 if t<3 else 0)
        if t<3:assert stdout==""
        if t==1:side_reply=plant(side,"apply",0,0,1,0,"direct")
        truth,actuator_effects=plant(p,"evaluate") # independent verifier, not consumer
        tape.append((t,expected_gen,action,stdout,truth,actuator_effects))
    assert side_reply==[0,0,-1,1]
    assert len(tape[-1][-1])==4
    # Independent integer recurrence replay, not imported plant step.
    i=j=1;gap=0;earliest=None
    for t,gen,action,stdout,y,effects in tape:
        bp=action==1 and bool(i) and t not in case
        bf=action==-1 and bool(j) and t not in case
        gap+=2*(j-i)+int(bp)-int(bf)
        i,j=i-int(bp),j-int(bf)
        assert tuple(y)==(i,j,gap,t+1,gen,3)
        assert effects[-1]==[t,gen,action,int(t in case)]
        if t==0:earliest=(i,j,gap,t+1)
    stop=not(i or j)
    o=plant(p,"observe")
    qualified_gap=external("certificate.py",p,"reader","A.0")
    assert qualified_gap==(gap if stop else None) and o==[4,2,i,j]
    with closing(open_db(c)) as log:
        sent=tuple(log.execute("select * from sent order by slot"))
        answers=tuple(log.execute("select * from replies order by slot"))
    assert sent==tuple((t,min(t,2),a) for t,a in enumerate(A))
    assert len(answers)==1 and answers[0][0]==3
    assert json.loads(answers[0][1])==[i,j,gap,4]
    request=(0,0,1)
    bit=external("certificate.py",p,"reader","A.0",*request)
    assert bit in (0,1)
    assert earliest==((1,1,0,1) if bit else (0,1,1,1))
    assert external("certificate.py",p,"reader","B.0",*request) is None
    assert external("certificate.py",p,"reader","A.0",0,2,1) is None
    with closing(sqlite3.connect(p)) as db,db:db.execute("delete from effects")
    assert external("certificate.py",p,"reader","A.0",*request) is None
    assert external("certificate.py",p,"reader","A.0")==qualified_gap
    assert plant(p,"observe")==o
    # Include everything available to this exact qualified terminal observer,
    # not oracle erasure names or the hidden effect rows.
    return {
      "old":earliest,"stop":stop,"side":True,"bit":bit,
      "view":[o,qualified_gap,sent,answers],
      "effects":tape,"side_reply":side_reply}

def same(a,b,retain):
    return a["view"]==b["view"] and (not retain or a["bit"]==b["bit"])

def verdict(worlds,obs,mode):
    retain=mode=="qualified-history"
    projection=lambda w: (obs[w]["view"],obs[w]["bit"] if retain else None)
    cells=defaultdict(set)
    for w in worlds:cells[bind(projection(w))].add(obs[w]["old"])
    result={};W={};offers={}
    for w in worlds:
        o=obs[w];v=bind(projection(w));d=bind([w,o])
        facts={"side"}
        facts.add("stop" if o["stop"] else "observed-nonstop")
        facts.add("old" if len(cells[v])==1 else "conflicting-old-fiber")
        # Separate same-information direct per-world pair scan.
        assert ("old" in facts)==all(o["old"]==obs[x]["old"] or not same(o,obs[x],retain) for x in worlds)
        result[d]=(w,v,facts,o["old"]);W[w]={d}
        for f in facts:offers[(w,f)]={d}
    return {t:audit(worlds,(t,),offers,W,result) for t in ("stop","side","old","observed-nonstop","conflicting-old-fiber")},cells

def main():
    with TemporaryDirectory() as t:
        obs={}
        for idx,k in enumerate(CASES):
            p=Path(t)/str(idx);p.mkdir()
            obs[k]=run_one(k,p)
    small=[w for w in CASES if len(w)<2]
    prior,_=verdict(small,obs,"no-history")
    full,cells=verdict(CASES,obs,"no-history")
    fixed,_=verdict(CASES,obs,"qualified-history")
    assert all(v=="witnessed" for k in ("stop","side","old") for v in prior[k].values())
    assert {w for w in CASES if full["stop"][w]!="witnessed"}=={(0,1),(2,3)}
    assert all((full["observed-nonstop"][w]=="witnessed")==(w in {(0,1),(2,3)}) for w in CASES)
    assert fixed["stop"]==full["stop"] and fixed["side"]==full["side"]
    assert all(v=="witnessed" for v in fixed["old"].values())
    amb=tuple(w for w in CASES if full["old"][w]!="witnessed")
    assert amb==((),(1,),(3,),(0,2),(1,3)), amb
    assert all((full["conflicting-old-fiber"][w]=="witnessed")==(w in amb) for w in CASES)
    assert max(map(len,cells.values()))==2 # One lawful bit is optimal on these fibers.
    print("original actuator and coordinator: all 11 zero/one/two-erasure histories")
    print("expanded support: stop 9/11, side 11/11, qualified old result 11/11")
    print("without historical bit: exact 6/11; affected older cases (), (1,), (3,)")
    print("unchanged gate agrees with full-pair direct comparator; one qualified bit exact")
    if len(sys.argv)>3:
        Path(sys.argv[3]).write_text(json.dumps([[list(k),obs[k]] for k in CASES],sort_keys=True,separators=(",",":"))+"\n")

if __name__=="__main__":main()
