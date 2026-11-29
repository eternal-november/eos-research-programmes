"""Validate independent trusted raw sources, without reading the controller's verdict."""
from collections import Counter,defaultdict
from copy import deepcopy
from itertools import product
import json,sys

class Reject(Exception):pass
def insist(p,name):
    if not p:raise Reject(name)

START=("L-fence","R-custody")
END=("R-fence","R-publish","D-cut","L-final","R-final","C-final","D-final")
SRC={"D":"D","K":"Q","P":"P","N":"P","F":"R","H":"R","S":"R"}
CUT={"D":8,"K":11,"P":9,"N":9,"F":10,"H":10,"S":10}

def radio(records,cap):
    sent=[];received=[];j=0;earlier=-1
    while j<len(records):
        rec=records[j]; j+=1
        insist(len(rec)==6 and rec[0]=="try","transport shape")
        _,clock,s,d,b,power=rec; t=int(clock); n=len(b)
        insist(t>earlier and power in ("0","1"),"transport ordering");earlier=t
        insist((d=="R" and t==0 and s=="P" and b in ("N2","P2")) or
               (d=="Base" and b[0] in SRC and s==SRC[b[0]] and t==CUT[b[0]]),
               "transport provenance")
        used=sum(len(v) for x,f,g,v in sent if f==s and t-x<=4)
        ok=used+n<=cap
        if ok:sent.append((t,s,d,b))
        used=sum(len(v) for x,f,g,v in received if g==d and t-x<=4)
        reaches=ok and power=="1" and used+n<=cap
        next_seen=j<len(records) and records[j][0]=="seen"
        insist(reaches==next_seen,"actual receipt accounting")
        if reaches:
            insist(records[j]==["seen",clock,s,d,b],"receipt correspondence")
            received.append((t,s,d,b));j+=1
    return ({(d,b[0]):b for t,s,d,b in received},
            {(d,b[0]):b for t,s,d,b in sent})

def rows(db,side=False):
    seq=db["effects"]
    insist(seq in ([[0,0,0,0]],[[0,0,0,0],[1,2,1,0]]) if not side
           else seq==[[0,0,1,0]],"native effect identity")
    return bool(len(seq)==2)

def at_fence(before,after,key):
    paid=rows(before);frozen,=before["plant"]
    insist(frozen[4:]==[3,0] and before["Charter"][0][5]==0,"actuator fence")
    insist(before["effects"]==after["effects"] and before["plant"]==after["plant"],
           "actuator effect after fence")
    owner=(0 if key=="L" else 1)
    prior=before["Renewal"]
    insist(prior in ([],[[1,owner,"Q",2,2]]) and (prior or not paid)
           and (key!="L" or bool(prior)),"native grant lineage")
    return paid,bool(prior)

def audit(raw):
    initial,capacity,cut,condition,arm=raw["case"]
    stages=tuple(x[0] for x in raw["snapshots"])
    insist(stages in (START+END,START+("R-renew",)+END),"snapshot causal order")
    T=dict(raw["snapshots"])
    W,X=radio(raw["wire"],capacity)
    lp,lgrant=at_fence(T["L-fence"],T["L-final"],"L")
    rp,rgrant=at_fence(T["R-fence"],T["R-final"],"R")
    current=T["C-final"]
    cp=rows(current)
    insist(T["D-final"]==T["D-cut"] and T["D-cut"]["effects"]==[[0,0,1,0]] and
           T["D-final"]["plant"][0][:2]==[0,0] and W.get(("Base","D"))=="D42",
           "independent real duty")
    lval="P2" if lp else "N2"
    insist(X.get(("R",lval[0]))==lval,"old source export")
    first=W.get(("R",lval[0]))
    insist(rgrant==(first=="N2")==("R-renew" in T),"earned intermediate scope")
    if rgrant:
        active=T["R-renew"]
        insist(active["plant"][0][4:]==[2,2] and
               active["Renewal"]==[[1,1,"Q",2,2]] and not rows(active),
               "actual intermediate grant")
    initial_store=[["L","Q",2,first]] if first else []
    insist(T["R-custody"]["Custody"]==initial_store and
           T["R-custody"]["Renewal"]==[],"first receipt custody")
    scoped=[["L","Q",2,"N2"]]
    rv="S2" if rp else "F2" if rgrant else "F0"
    pubstore=T["R-publish"]["Custody"]
    insist(T["R-fence"]["effects"]==T["R-publish"]["effects"],"R publish cut")
    compact=X.get(("Base","H"))
    if compact:
        insist(first=="N2" and pubstore==scoped and rgrant,"typed packed custody")
        insist(compact==("H1" if rp else "H0") and
               not any(("Base",x) in X for x in ("N","P","F","S")),"packed projection")
    else:
        insist(X.get(("Base",lval[0]))==lval and X.get(("Base",rv[0]))==rv,
               "separate closure projection")
    rec,ka,kb,stamp=raw["clock"]
    insist(rec==ka and rec<cut and kb<=stamp and stamp+ka-kb==cut and
           current["ActiveLocalClock"]==[[cut]],"independent active clock")
    insist(X.get(("Base","K"))==f"K{ka-kb}","bridge source meaning")
    qualified_l=(W.get(("Base","N"))=="N2" and W.get(("Base","F")) in ("F0","F2"))
    qualified_joint=qualified_l or W.get(("Base","H"))=="H0"
    commanded=qualified_joint and W.get(("Base","K"))=="K0" and cut<3
    insist(cp==commanded,"actual action versus scoped local permit")
    if cp:
        insist(current["Renewal"]==[[1,0,"Q",2,2]] and current["plant"][0][4:]==[2,2],
               "new actual role")
    insist(sum((lp,rp,cp))<=1,"actual at most one")
    # Fixed before replay, separate from whether the checked policy chose
    # to act. Some modes outside this scope still have real earlier service.
    required=initial=="L-paid" or (initial=="R-paid" and condition!="first-lost") or (
        cut==2 and (capacity==9 or cap_floor(arm,condition)))
    insist(not required or any((lp,rp,cp)),"positive service floor")
    return (int(cp),int(any((lp,rp,cp))),int(required))

def cap_floor(arm,condition):
    return arm in ("ordinary","bundle") and condition=="clear"

def replaced(raw,func):
    x=deepcopy(raw);func(x);return x

def negate_early(x):
    for r in x["wire"]:
        if r[3]=="R":r[4]="P2"
def wrong_generation(x):
    dict(x["snapshots"])["R-publish"]["Custody"][0][2]=1
def remove_fence(x):
    dict(x["snapshots"])["R-fence"]["plant"][0][4:]=[2,2]
def vanish_diagnostic(x):
    x["wire"]=[r for r in x["wire"] if r[2]!="D"]
def vanish_stop(x):
    D=dict(x["snapshots"])["D-final"];D["effects"]=[[0,0,0,0]]
def substitute_bridge(x):
    for r in x["wire"]:
        if r[2]=="Q":r[4]="K1"
def role_era(x):
    dict(x["snapshots"])["C-final"]["Renewal"][0][-1]=1
def move_capture(x):
    x["clock"][:3]=[3,3,3]
def hide_callback(x):
    x["wire"]=[r for r in x["wire"] if not(r[0]=="seen" and r[2]=="R")]

def untyped_main_counts(raw):
    return sum(len(db["effects"])>1 for k,db in raw["snapshots"]
              if k in ("L-final","R-final","C-final"))

def tests(raw):
    table={
        "first receipt status":(negate_early,"old source export"),
        "stale custody":(wrong_generation,"typed packed custody"),
        "terminal report without fence":(remove_fence,"actuator fence"),
        "omitted physical side progress":(vanish_stop,"independent real duty"),
        "omitted radio diagnostic":(vanish_diagnostic,"independent real duty"),
        "wrong clock conversion":(substitute_bridge,"bridge source meaning"),
        "wrong effective authority":(role_era,"new actual role"),
        "future capture used at old cut":(move_capture,"independent active clock"),
        "missing callback with same attempted message":(hide_callback,"actual receipt accounting"),
    }
    for name,(fn,why) in table.items():
        mutated=replaced(raw,fn)
        assert untyped_main_counts(mutated)==untyped_main_counts(raw)==1
        try:audit(mutated)
        except Reject as bad:assert str(bad)==why,(name,str(bad),why)
        else:raise AssertionError(("undetected",name))
        print(name,why)

def main():
    records=[json.loads(x) for x in open(sys.argv[1])]
    assert len(records)==144
    assert {tuple(raw["case"]) for raw in records}==set(product(
        ("pending","R-paid","L-paid"),(7,9),(2,3),
        ("clear","first-lost","archive-lost","stale-archive"),("separate","bundle","ordinary")))
    count=defaultdict(Counter)
    for raw in records:
        later,actual,required=audit(raw)
        c=count[raw["case"][-1]]
        c["later"]+=later;c["actual"]+=actual;c["required"]+=required;c["traces"]+=1
    for arm,stats in sorted(count.items()):print(arm,sorted(stats.items()))
    assert count["bundle"]==count["ordinary"]
    tests(next(x for x in records if x["case"]==["pending",7,2,"clear","bundle"]))
if __name__=="__main__":main()
