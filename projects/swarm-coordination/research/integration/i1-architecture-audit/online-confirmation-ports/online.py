"""Live two-stage controller; proof-side fault inputs never enter either port."""
from collections import Counter
from contextlib import closing
from dataclasses import asdict,dataclass
from itertools import product
from pathlib import Path
from subprocess import PIPE,Popen
from tempfile import TemporaryDirectory
import json
import sqlite3
import sys
sys.path.insert(0,str(Path(sys.argv[5]).resolve()))
from custody import (Q, DELIVERY, CONFIRM, decode, apply_plant, open_inbox,
                     accept, get, transfer, plant, export, report_status,
                     confirm, Exact, PAIRS)
from bridge import Atom,Bridge,Edge,Move

WIRE=Path(sys.argv[4]).resolve()

@dataclass(frozen=True)
class Authority:
    name: str
    epoch: int
    def peer(self):return f"{self.name}@{self.epoch}"

@dataclass(frozen=True)
class Prepare:
    authority: Authority
    first: int|None
    qualified: bool
    cut: int

@dataclass(frozen=True)
class Attempt:
    origin: Authority
    cut: int
    token: str="c"

@dataclass(frozen=True)
class EffectPort:
    raw: str
    sent: Attempt|None
    current: Authority
    scope: Prepare
    cut: int

class Wire:
    def __enter__(self):
        self.p=Popen([WIRE],stdin=PIPE,stdout=PIPE,text=True)
        return self
    def __exit__(self,*args):
        self.p.stdin.close()
        code=self.p.wait()
        self.p.stdout.close()
        if args[0] is None:assert code==0
    def event(self,op,t,src="-",p="-",good=True):
        self.p.stdin.write(f"{op} {t} {src} {p} {int(good)}\n")
        self.p.stdin.flush()
        line=self.p.stdout.readline().split()
        assert len(line)==3
        return line[0],int(line[1]),bool(int(line[2]))

def set_authority(db,actor):
    with closing(sqlite3.connect(db,isolation_level=None)) as c:
        c.execute("BEGIN IMMEDIATE")
        c.execute("DELETE FROM confirm_scope")
        c.execute("INSERT INTO confirm_scope VALUES (?,?)",(actor.peer(),Q.key))
        c.commit()

def actual_grant(db):
    with closing(sqlite3.connect(db)) as c:
        (s,)=c.execute("SELECT peer FROM confirm_scope WHERE key=?",(Q.key,)).fetchone()
    name,epoch=s.split("@")
    return Authority(name,int(epoch))

def qualification(db,paths,at):
    authority=actual_grant(db)
    with closing(open_inbox(paths[authority])) as c:
        r=get(c,Q)
    return Prepare(authority,r.first if r else None,
                   bool(r and r.recipient=="prior" and r.query==Q),at)

class Port:
    """Compute permitted local disposition from observations, not success leaves."""
    def inputs(self,x):return ((x,x),)
    def end(self,x):return x=="selected"
    def condition(self,x):return True
    def moves(self,x):
        return (Move("hold",True),Move("issue" if isinstance(x,Prepare) else "confirm",True))
    @staticmethod
    def ready(p):
        return p.qualified and p.first is not None and p.first<=DELIVERY and p.cut<=CONFIRM
    def edge(self,x,m):
        if isinstance(x,Prepare):
            want="issue" if self.ready(x) else "hold"
        else:
            s=x.sent
            valid=bool(s and x.raw==f"{s.origin.name}:Base:{s.token}" and
                       x.current==s.origin==x.scope.authority and self.ready(x.scope) and
                       s.cut<=x.cut<=CONFIRM)
            want="confirm" if valid else "hold"
        return (Edge("selected",False,True),) if m.effect==want else ()

def choose(observed):
    root=frozenset({Atom(observed)})
    b=Bridge(Port())
    assert b.rank(root,1)==1
    return b.choose(root,1,observed)[0].effect

def issue_direct(o):
    if not o.qualified or o.first is None:return None
    if o.first>DELIVERY or o.cut>CONFIRM:return None
    return Attempt(o.authority,o.cut)

def gate_direct(e):
    if e.sent is None or not e.sent.cut<=e.cut<=CONFIRM:return False
    if e.raw.split(":")!=[e.sent.origin.name,"Base",e.sent.token]:return False
    return (e.scope.authority==e.current==e.sent.origin and e.scope.first is not None and
            e.scope.qualified and e.scope.first<=DELIVERY and e.scope.cut<=CONFIRM)

def settle(e,db,paths,arm):
    if not (choose(e)=="confirm" if arm=="shared" else gate_direct(e)):return False,False
    # Reread qualified actual receipt, then source atomically checks the
    # key+epoch permit again in the native durable confirmation transaction.
    a=e.sent
    assert a is not None
    with closing(open_inbox(paths[a.origin])) as b:
        row=get(b,Q)
    assert row and row.first==e.scope.first and row.recipient=="prior"
    with closing(sqlite3.connect(db,isolation_level=None)) as c:
        return True,confirm(c,a.origin.peer(),Q,Exact(Q,row.payload),decode)

def one(root,base,change,path_good,credit_mode,rival,arm,before_rival=False):
    orig,state,_,key,side=base
    db=root/"actuator"; standalone=root/"side"
    with closing(sqlite3.connect(orig)) as a,closing(sqlite3.connect(db)) as b:a.backup(b)
    with closing(sqlite3.connect(side)) as a,closing(sqlite3.connect(standalone)) as b:a.backup(b)
    p0=Authority("Q",2);p1=Authority("P",3);rebound=Authority("Q",4)
    inbox=root/"prior";paths={who:root/who.peer() for who in (p0,p1,rebound)}
    with closing(open_inbox(inbox)) as c:
        accept(c,key,9 if change=="late" else 8,"prior")
    transfer(inbox,paths[p0],change!="missing");inbox.unlink()
    with closing(sqlite3.connect(db,isolation_level=None)) as c:
        assert report_status(c,Q)=="owed"
        c.execute("DELETE FROM export_scope")
        assert export(c,"reader",Q,decode) is None
    set_authority(db,p0)
    def pre(q):
        if arm=="direct":return issue_direct(q)
        return Attempt(q.authority,q.cut) if choose(q)=="issue" else None
    with Wire() as w:
        prior=w.event("work",8,"P","x"*62)
        diag=w.event("work",9,"P","d")
        assert prior==("P:Base:"+"x"*62,62,False)
        assert diag==("P:Base:d",63,False)
        preview=qualification(db,paths,9)
        tentative=pre(preview)
        request_reserve=credit_mode=="reserve" and tentative is not None
        assert w.event("reserve" if request_reserve else "observe",9)==("room",63,request_reserve)
        held=request_reserve
        def handoff():
            if change in {"move","move-empty"}:
                set_authority(db,p1);transfer(paths[p0],paths[p1],change=="move")
        if before_rival:
            handoff()
            # Revoking the actual supplier need not abandon the named
            # duty. Release only this known-useless last-cut unit.
            if held and pre(qualification(db,paths,9)) is None:
                assert w.event("release",9)==("released",63,False)
                held=False
        optional_paid=False
        if rival:
            r=w.event("rival",9,"P","r")
            assert r==(("withheld",63,True) if held else ("P:Base:r",64,False))
            optional_paid=r[0]=="P:Base:r"
        if not before_rival:handoff()
        live=qualification(db,paths,10)
        act=pre(live) # no path-good flag, future receipt or proof outcome
        retained=(tentative is not None and act is not None and tentative.origin==act.origin)
        obs="-";rx=64 if optional_paid else 63
        if act:obs,rx,_=w.event("ack",10,act.origin.name,act.token,path_good)
        if change=="effect-revoke":
            # Same address reappears under a new epoch after native delivery.
            set_authority(db,rebound);transfer(paths[p0],paths[rebound],True)
        side_effect=plant(standalone,"apply",1,0,0,0,"direct")
        assert side_effect==[0,0,-1,2]
        e=EffectPort(obs,act,actual_grant(db),live,10)
        if change=="commit-revoke":
            # Context changes after the legitimate observation passed to
            # the matcher. The source must still recheck at actual write.
            set_authority(db,rebound);transfer(paths[p0],paths[rebound],True)
        authorization_attempt,paid=settle(e,db,paths,arm)
    with closing(sqlite3.connect(db)) as c:
        assert report_status(c,Q)==("confirmed" if paid else "owed")
    assert tuple(plant(db,"evaluate")[0])==state and plant(db,"evaluate")[1]==[]
    eligible=change not in ("missing","late","move-empty")
    arrive=eligible and path_good and (held or not rival)
    assert bool(act)==eligible and (obs!="-")==arrive
    assert authorization_attempt==(arrive and change!="effect-revoke")
    assert paid==(arrive and change not in {"effect-revoke","commit-revoke"})
    if act and change=="move":assert act.origin==p1 and not retained
    trace={"phase":change,"initial":asdict(preview),"issue":asdict(live),
           "effect_port":asdict(e),"commit_epoch":actual_grant(db).peer(),
           "attempted_db":authorization_attempt,"paid":paid,"side_effect":side_effect,
           "diagnostic":diag[0],"optional_paid":optional_paid,"receive_debit":rx}
    return (tentative.origin if tentative else None,act,obs,paid,rx,retained,authorization_attempt,optional_paid,trace)

def main():
    with TemporaryDirectory() as tmp:
        home=Path(tmp);base=[]
        for i,erasures in enumerate(PAIRS):
            r=home/f"physical{i}";r.mkdir();base.append(apply_plant(r,erasures))
        assert base[0][1:3]==base[1][1:3] and base[0][3]!=base[1][3]
        c=Counter();paired={};audit=[]
        for j,(idx,change,ok,layer,rival) in enumerate(product(
                (0,1),("steady","move","move-empty","effect-revoke","commit-revoke","late","missing"),
                (False,True),("observe","reserve"),(False,True))):
            ans=[]
            for arm in ("shared","direct"):
                root=home/f"{j}-{arm}";root.mkdir()
                ans.append(one(root,base[idx],change,ok,layer,rival,arm))
            assert ans[0]==ans[1]
            t,issued,obs,paid,rx,retained,attempt,optional,trace=ans[0]
            audit.append(trace)
            if ok and not rival and change in {"steady","effect-revoke","commit-revoke"}:
                paired[idx,layer,change]=(obs,paid,attempt)
            c["runs"]+=1
            c["issued"]+=int(issued is not None)
            c["arrived"]+=int(obs!="-")
            c["confirmed"]+=int(paid)
            c["refused_at_commit"]+=int(attempt and not paid)
            c["rebound"]+=int(bool(issued and t and issued.origin!=t))
        for idx,layer in product((0,1),("observe","reserve")):
            assert paired[idx,layer,"steady"]==("Q:Base:c",True,True)
            assert paired[idx,layer,"effect-revoke"]==("Q:Base:c",False,False)
            assert paired[idx,layer,"commit-revoke"]==("Q:Base:c",False,True)
        release={}
        for idx,change,early in product((0,1),("move","move-empty"),(False,True)):
            ans=[]
            for arm in ("shared","direct"):
                root=home/f"release{idx}-{change}-{early}-{arm}";root.mkdir()
                ans.append(one(root,base[idx],change,True,"reserve",True,arm,early))
            assert ans[0]==ans[1]
            release[idx,change,early]=(ans[0][3],ans[0][-2])
            audit.append(ans[0][-1] | {"release_check":True})
            assert release[idx,change,early]==((True,False) if change=="move" else (False,early))
        if len(sys.argv)>6:
            Path(sys.argv[6]).write_text(json.dumps(audit)+"\n")
        print(dict(c))
        print("Both live-port controller and equally informed direct matcher execute each case.")
        print("Identical actual Q callbacks may differ after same-address authority replacement; wrong epoch cannot commit even after a matcher has observed permission.")
        print("Eight release checks: a timely known custody loss frees the rival without falsely paying the old duty; a later loss cannot restore its missed turn.")
        print("Each actual selected radio diagnostic and separate brake proceeds; staged affordability is not a delivery guarantee.")
if __name__=="__main__":main()
