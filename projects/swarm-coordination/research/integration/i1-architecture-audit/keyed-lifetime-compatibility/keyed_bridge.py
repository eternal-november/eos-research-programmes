"""Bridge #991 consuming credits from the exact #972 SQLite worker."""
from contextlib import closing
from dataclasses import dataclass
from itertools import product
from pathlib import Path
import json
import shutil
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory

BASE=Path(sys.argv[1]).resolve()
BRIDGE=Path(sys.argv[2]).resolve()
sys.path.insert(0,str(BASE))
sys.path.insert(0,str(BRIDGE))
from bridge import Atom, Bridge, Edge, Move
from monitor import Duties
from native import D, E, S, W, pos
AUGMENT=len(sys.argv)>3 and sys.argv[3]=="live-side"
if AUGMENT:
    from side_fixture import WORKER,run
else:
    from worker_keyed import run
    WORKER=BASE/"worker_keyed.py"

CHOICES=("hold","west","east")
TYPE=("old","setup")
SIDE=("north","south")
OWNER={"north":W,"south":E}

@dataclass(frozen=True)
class KeyedNode:
    world: tuple
    prefix: tuple
    credits: Duties

@dataclass(frozen=True)
class Row:
    credits: Duties
    admissible: bool
    status: str
    credit2: int

def truth(p):
    data,events,receipts=run(p,"truth",[])
    return data,events,{s:(t,tuple(json.loads(x))) for s,t,x in receipts}

def actual_claim(p):
    res=run(p,"key",[])
    return tuple() if not res else (res[0],tuple(res[1]))

def set_up(db,w,launch):
    side,kind,stop=w
    assert run(db,"init",[])=="ready"
    assert run(db,"first",[])=="applied"
    pre=subprocess.run([sys.executable,"-B",str(WORKER),str(db),
                        "crash-entry",kind],capture_output=True)
    assert pre.returncode==82 and not pre.stdout,pre.stderr.decode()
    if launch:
        with closing(sqlite3.connect(db)) as conn,conn:
            conn.execute("create table local_permit(name primary key,first,last)")
            conn.execute("insert into local_permit values ('recovery',2,5)")
    assert run(db,"fault",[side])=="applied"
    assert run(db,"issue",["2","right" if side=="north" else "left","2"])=="applied"
    assert run(db,"issue",["3","exit","2"])=="applied"
    s,log,r=truth(db)
    assert s["phase"]==4 and s["owner"]==OWNER[side]
    assert r["D"]==(2,(D,4,4)) and r["S"][0]==3
    old=actual_claim(db)
    assert bool(old)==(kind=="old")
    if old:assert old==(1,(0,2,2))
    if stop:assert run(db,"stop",[])=="applied"
    s,_,r=truth(db)
    assert s["stopped"]==stop
    # New deciding compartment is intentionally not allowed to read the
    # older geometry, exact S receipt body, or key. D is unaffected.
    hidden=(s["phase"],s["grant"],r["D"],r["S"][0])
    return hidden,(s["owner"],s["stopped"]),old

def apply(db,node,cmd):
    s,log0,receipts0=truth(db)
    logical=4+len(node.prefix)
    assert logical<=5 and s["grant"]==2
    had=actual_claim(db)
    assert bool(had)==(node.credits.old=="paid"),(node,had)
    ntime=s["phase"]
    if cmd=="hold":reply="hold"
    else:
        reply=run(db,"issue",[str(ntime),cmd,"2"])
        if had:
            # The selected native worker returns the exact durable
            # historical operation before selecting any new effect.
            assert reply==["historical",had[0],list(had[1])]
            assert truth(db)==(s,log0,receipts0)
        if not had and s["stopped"]:assert reply=="denied"
    a,log1,rec1=truth(db)
    permitted=(cmd=="hold" or (reply!="denied"))
    # Fill an unused scheduled cut for completed replay tables. This is
    # a distinct ordinary wait, not a debit/credit on the historical read.
    # No new simulator time is invented in an admitted stopped history.
    if a["phase"]==ntime and not s["stopped"]:
        assert run(db,"issue",[str(ntime),"wait","2"])=="applied"
    after=actual_claim(db)
    a,log2,rec2=truth(db)
    assert rec2["S"]==receipts0["S"] and rec2["D"]==receipts0["D"]
    assert len(rec2)<=(4 if AUGMENT else 3)
    side_credit=0
    if AUGMENT:
        if logical==5 and not s["stopped"]:
            assert rec2["D2"]==(5,(D,4,3))
            assert sum(1 for row in log2 if row[0]==logical)==1
            side_credit=1
        else:
            assert "D2" not in rec2
    credit=int(not had and bool(after))
    if credit:
        assert after[0]==logical and after[1]==(OWNER[node.world[0]],2,2)
    elif had:assert after==had
    return Row(node.credits.at_cut(credit,side_credit,logical,5),permitted,
               "historical" if isinstance(reply,list) else reply,credit)

def native_rows(temp):
    dbs={}
    views={}
    roots={}
    rows={}
    for n,w in enumerate(product(SIDE,TYPE,(False,True))):
        dest=temp/f"seed{n}.db"
        views[w]=set_up(dest,w,True)
        roots[w]=KeyedNode(w,(),Duties("paid" if views[w][2] else "owed","owed" if AUGMENT else "paid"))
        dbs[w,()]=dest
        for p in ((),*((c,) for c in CHOICES)):
            for j,cmd in enumerate(CHOICES):
                here=temp/f"seq{n}_{''.join(str(CHOICES.index(x)) for x in p)}_{j}.db"
                shutil.copyfile(dbs[w,p],here)
                node=roots[w] if not p else KeyedNode(w,p,rows[w,p[:-1],p[-1]].credits)
                row=apply(here,node,cmd)
                rows[w,p,cmd]=row
                dbs[w,(*p,cmd)]=here
    root_public={v[0] for v in views.values()}
    assert len(root_public)==1
    assert len(rows)==96 and len(roots)==8
    return rows,views,roots

class KeyedGame:
    def __init__(self,rows,view,disclose,projection="owner",owner_first=False):
        self.rows=rows;self.view=view;self.disclose=disclose
        self.projection=projection;self.owner_first=owner_first
    def inputs(self,node):
        if len(node.prefix)==2 or (node.world[2] and not node.credits.done):
            return ()
        raw,grant,_=self.view[node.world]
        # A late grant is not visible at the first irrevocable output.
        stamp=None
        if len(node.prefix)>=self.disclose:
            el=self.view[node.world]
            if self.projection=="owner":stamp=grant
            elif self.projection=="credit":stamp=bool(el[2])
            elif self.projection=="covered-west":
                # This family-specific qualified interface exposes a
                # choice certificate, not its source's old receipt body.
                stamp=bool(el[2]) or grant[0]==W
            else:raise ValueError(self.projection)
        return (((raw,len(node.prefix),stamp),node),)
    def condition(self,node):return len(node.prefix)==0
    def end(self,node):return node.credits.done and len(node.prefix)==2
    def moves(self,node):return tuple(Move(x,True) for x in CHOICES)
    def legal_row(self,node,cmd):
        row=self.rows[node.world,node.prefix,cmd]
        if self.owner_first and cmd!="hold" and self.view[node.world][1][0]!=(W if cmd=="west" else E):return None
        return row if row.admissible else None
    def edge(self,node,move):
        row=self.legal_row(node,move.effect)
        if row is None:return ()
        p=(*node.prefix,move.effect)
        return (Edge(KeyedNode(node.world,p,row.credits),False,True),)

def direct(game,worlds):
    if any(not tuple(game.inputs(w)) for w in worlds):return False
    first={}
    for w in worlds:first.setdefault(next(iter(game.inputs(w)))[0],[]).append(w)
    for cell in first.values():
        chosen=None
        for a in CHOICES:
            by_second={}
            for w in cell:
                o=game.legal_row(w,a)
                if o is None:break
                p=KeyedNode(w.world,(a,),o.credits)
                if not tuple(game.inputs(p)):break
                by_second.setdefault(next(iter(game.inputs(p)))[0],[]).append(p)
            else:
                if all(any(all((r:=game.legal_row(w,b)) is not None and r.credits.done
                               for w in ps) for b in CHOICES) for ps in by_second.values()):
                    chosen=a;break
        if chosen is None:return False
    return True

def follow(temp,game,initial,world,phase):
    # Execute an actual second fresh process crash/recovery rather than
    # report the leaf as a policy replay.
    dst=temp/f"verify_{phase}_{world[0]}_{world[1]}_{int(world[2])}.db"
    set_up(dst,world,True)
    b=initial
    node=next(x.plant for x in initial if x.plant.world==world)
    for remain in (2,1):
        lbl=next(iter(game.r.inputs(node)))[0]
        cmd,b=game.choose(b,remain,lbl)
        out=apply(dst,node,cmd.effect)
        assert out.admissible
        node=KeyedNode(world,(*node.prefix,cmd.effect),out.credits)
    assert node.credits.done

def main():
    with TemporaryDirectory() as work:
        path=Path(work)
        rows,obs,roots=native_rows(path)
        live=lambda s,k:(s,k,False)
        L={live("north","setup"),live("south","old")}
        R={live("north","old"),live("south","setup")}
        F=L|R
        stops=F|{("north","setup",True)}
        assert {k[0] for k in L}=={k[0] for k in R} and {k[1] for k in L}=={k[1] for k in R}
        count=0
        for label,worlds,view,should,first in (
                ("left correlated",L,3,True,"west"),
                ("right correlated",R,3,True,"east"),
                ("full blind",F,3,False,None),
                ("full late",F,1,False,None),
                ("full effect-owner",F,0,True,None),
                ("effect-owner with unpaid early stop",stops,0,False,None)):
            r=KeyedGame(rows,obs,view)
            q=frozenset(Atom(roots[k]) for k in worlds)
            b=Bridge(r);v=b.rank(q,2)
            assert bool(v)==should==direct(r,[roots[w] for w in worlds])
            if first:assert list(b.policy[q,2].values())[0][0].effect==first
            if should:
                for w in worlds:follow(path,b,q,w,count)
            count+=1
        for direction in SIDE:
            for kind in TYPE:
                w=(direction,kind,True)
                assert rows[w,(),"hold"].credits.side==("owed" if AUGMENT else "paid")
                assert rows[w,("hold",),"hold"].credits.old==("paid" if kind=="old" else "failed")
        for k,(label,support,mode,owner_first,win) in enumerate((
                ("only actual receipt membership",F,"credit",False,False),
                ("qualified one-bit compatibility",F,"covered-west",False,True),
                ("test owner before reading historical result",L,"owner",True,False),
                ("test owner before reading historical result",R,"owner",True,False))):
            dis=3 if owner_first else 0
            r=KeyedGame(rows,obs,dis,mode,owner_first)
            q=frozenset(Atom(roots[w]) for w in support)
            b=Bridge(r);v=b.rank(q,2)
            assert bool(v)==win==direct(r,[roots[w] for w in support]),label
            if win:
                for w in support:follow(path,b,q,w,20+k)
        if AUGMENT:
            for w in F:
                # Withholding both old commands still services the
                # independent physical D2 job in the same native history.
                h=rows[w,("hold",),"hold"].credits
                assert h.side=="paid" and h.old==("paid" if w[1]=="old" else "failed")
            print("Live side extension: four hold/hold histories pay D2's native phase-5 movement; all 12 positive replays pay it too.")
        print("96 keyed native transition rows; bridge and direct agree on all ten declared supports/interfaces.")
        print("Equal plant/debt marginals: paired families require opposite replays; unrestricted, late and unpaid-stop variants lose.")
        print("Twelve positive policy runs retained exact named credit and preserved both independent receipts.")
        print("Credit alone is insufficient; one timely compatibility bit suffices. Owner-first blocking loses both blind paired supports.")
if __name__=="__main__":main()
