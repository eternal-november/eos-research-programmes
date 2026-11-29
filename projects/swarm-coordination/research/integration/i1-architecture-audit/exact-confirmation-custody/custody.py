"""Source-backed exact-reply custody handoff after withdrawal of fresh export."""
from contextlib import closing
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import sqlite3
import sys

LEGACY=Path(sys.argv[1]).resolve()
BRAKE=Path(sys.argv[2]).resolve()
BRIDGE=Path(sys.argv[3]).resolve()
WIRE=Path(sys.argv[4]).resolve()
sys.path[:0]=[str(LEGACY),str(BRAKE),str(BRIDGE)]
from bridge import Atom,Bridge,Edge,Move
from reporting import Exact,Query,confirm,export,init,report_status
from coordinator import plant,open_db
from certificate import decoded,read
import subprocess
import shutil

Q=Query("A.0","pulse:0/0/+1")
DELIVERY=8
CONFIRM=10
PAIRS=((0,2),(1,3))
decode=lambda b:decoded(int(b))

@dataclass(frozen=True)
class Receipt:
    query: Query
    payload: tuple
    first: int
    recipient: str

def apply_plant(root,erasures):
    db=root/"actuator"; log=root/"planner"; side=root/"side"
    assert plant(db,"start")==plant(side,"start","side")=="ready"
    with closing(sqlite3.connect(db,isolation_level=None)) as c:
        c.execute("CREATE TABLE history_scope(principal,incarnation,slot,epoch,action)")
        c.execute("INSERT INTO history_scope VALUES ('reader','A.0',0,0,1)")
        init(c,"reader","prior",Q)
        c.execute("CREATE TABLE report_binding(key TEXT PRIMARY KEY)")
        c.execute("INSERT INTO report_binding VALUES (?)",(Q.key,))
        c.execute("""CREATE TRIGGER first_pulse AFTER INSERT ON effects
                     WHEN NEW.slot=0 AND NEW.gen=0 AND NEW.a=1
                     BEGIN INSERT INTO report(key,evidence)
                       SELECT key,CAST(NEW.erased AS TEXT) FROM report_binding;
                     END""")
    for i,m in enumerate((1,1,-1,-1)):
        if i in (1,2):assert plant(db,"replace",i,3)=="replaced"
        r=subprocess.run([sys.executable,"-B",str(BRAKE/"coordinator.py"),
                          *map(str,(log,db,i,min(i,2),m,int(i in erasures),"direct",int(i<3)))],
                         text=True,capture_output=True)
        assert r.returncode==(73 if i<3 else 0),r.stderr
        if i==0:saved=tuple(plant(db,"evaluate")[0][:4])
        if i==1:assert plant(side,"apply",0,0,1,0,"direct")==[0,0,-1,1]
        if i==3:assert json.loads(r.stdout)==[0,0,4,4]
    state0=tuple(plant(db,"evaluate")[0])
    oracle=tuple(decoded(read(db,"reader","A.0",0,0,1)))
    assert oracle==saved
    with closing(open_db(log)) as c:
        journal=tuple(tuple(c.execute(x).fetchall()) for x in
                    ("SELECT * FROM sent ORDER BY slot","SELECT * FROM replies"))
    with closing(sqlite3.connect(db,isolation_level=None)) as c:
        c.execute("DELETE FROM effects")
        assert read(db,"reader","A.0",0,0,1) is None
        wanted=export(c,"reader",Q,decode)
        assert wanted==Exact(Q,saved)
    return db,state0,journal,wanted,side

def open_inbox(path):
    c=sqlite3.connect(path,isolation_level=None)
    c.execute("""CREATE TABLE IF NOT EXISTS inbox(
                 key TEXT PRIMARY KEY,value TEXT NOT NULL,first INTEGER NOT NULL,
                 recipient TEXT NOT NULL)""")
    return c

def get(c, q):
    row=c.execute("SELECT value,first,recipient FROM inbox WHERE key=?",(q.key,)).fetchone()
    return None if row is None else Receipt(q,tuple(json.loads(row[0])),row[1],row[2])

def accept(c,msg,step,original):
    c.execute("BEGIN IMMEDIATE")
    c.execute("INSERT OR IGNORE INTO inbox VALUES (?,?,?,?)",
              (msg.query.key,json.dumps(msg.value),step,original))
    read=get(c,msg.query)
    assert read and read.payload==msg.value and read.recipient==original
    c.commit()
    return read

def transfer(source,dest,certified):
    """The host supplies qualified custody; a plain unnamed cache is not evidence."""
    with closing(open_inbox(source)) as src,closing(open_inbox(dest)) as out:
        exact=get(src,Q)
        if certified and exact is not None:
            a=accept(out,Exact(exact.query,exact.payload),exact.first,exact.recipient)
            assert a==exact

def attempt_confirm(actuator,dest,peer,now,qualified,enforce_confirm_window=True):
    # Read genuine accepted evidence under this successor's scoped custody,
    # and preserve historical time. Never infer acceptance from the outbox.
    if not qualified:return False
    with closing(open_inbox(dest)) as c:
        row=get(c,Q)
    if row is None or row.recipient!="prior" or row.first>DELIVERY:return False
    if enforce_confirm_window and now>CONFIRM:return False
    with closing(sqlite3.connect(actuator,isolation_level=None)) as c:
        return confirm(c,peer,Q,Exact(Q,row.payload),decode)

@dataclass(frozen=True)
class Evidence:
    first: int|None
    custody: bool
    authority: bool
    now: int
    valid: bool=False
    arrived: bool|None=None

class Model:
    def __init__(self,out,visible=True):
        self.out=out
        self.visible=visible
    def inputs(self,w):
        if self.visible:
            # The old acceptance time is readable only from custody,
            # never revealed to a receiver whose checkpoint lacks it.
            label=(w.first if w.custody else None,w.authority,w.now,w.arrived)
        else:label=("owed",w.now)
        return ((label,w),)
    def condition(self,w):return True
    def end(self,w):return w.valid
    def moves(self,w):return Move("wait",False),Move("confirm",True)
    def edge(self,w,m):
        if m.effect=="wait":return (Edge(w,True,True),)
        ok=self.out[w]
        if not ok:return ()
        return (Edge(Evidence(w.first,w.custody,w.authority,w.now,True,w.arrived),False,True),)

def sweep(root,base):
    base_db,state,journal,wanted,side=base
    out={}
    for n,(cut,custody,authority,now) in enumerate(product((None,8,9),(False,True),(False,True),(10,11))):
        w=Evidence(cut,custody,authority,now)
        d=root/f"case{n}";d.mkdir()
        actuator=d/"actuator";original=d/"prior";backup=d/"renewal"
        # SQLite's backup from a closed trace is used for independent
        # alternatives, not offered as a concurrent handoff primitive.
        with closing(sqlite3.connect(base_db)) as src,closing(sqlite3.connect(actuator)) as dst:
            src.backup(dst)
        if cut is not None:
            with closing(open_inbox(original)) as c:
                a=accept(c,wanted,cut,"prior")
                # Losing a subsequent acknowledgement and retrying cannot
                # change when the receiver first paid the report.
                b=accept(c,wanted,10,"prior")
                assert a==b and b.first==cut
                assert c.execute("SELECT count(*) FROM inbox").fetchone()==(1,)
        with closing(sqlite3.connect(actuator,isolation_level=None)) as c:
            assert report_status(c,Q)=="owed"
            c.execute("DELETE FROM export_scope")
            c.execute("DELETE FROM confirm_scope WHERE peer='prior'")
            if authority:c.execute("INSERT INTO confirm_scope VALUES (?,?)",("renewal",Q.key))
            assert export(c,"reader",Q,decode) is None
        transfer(original,backup,custody)
        # Old receiver is inaccessible to either candidate after the cut.
        original.unlink(missing_ok=True)
        ans=attempt_confirm(actuator,backup,"renewal",now,custody)
        with closing(sqlite3.connect(actuator)) as c:
            assert report_status(c,Q)==("confirmed" if ans else "owed")
        side_db=d/"side"
        shutil.copyfile(side,side_db)
        assert plant(side_db,"apply",1,0,0,0,"direct")==[0,0,-1,2]
        assert tuple(plant(actuator,"evaluate")[0])==state
        assert (plant(actuator,"evaluate")[1])==[]
        out[w]=ans
    return out

def radio_sweep(root,base):
    base_db,state,_,wanted,side=base
    decisions={}
    for n,(now,path,payload,pay) in enumerate((
            (10,1,"c",True),(10,0,"c",False),(10,1,"cc",False),(11,1,"c",False))):
        # Real selected source calls retain the earlier receiver history
        # in one rolling epoch. The critical owner's phase is not created
        # from the radio driver's internal global truth.
        base_rx="r"*62
        req=f"8 1 0 P Base {base_rx}\n9 1 0 P Base d\n{now} {path} 0 Q Base {payload}\n"
        wire=subprocess.run([str(WIRE)],input=req,text=True,capture_output=True,check=True)
        msgs=wire.stdout.splitlines()
        assert msgs[:2]==[f"P:Base:{base_rx}","P:Base:d"]
        emitted=(path==1 and len(payload)==1)
        assert msgs[2]==(f"Q:Base:{payload}" if emitted else "-")
        d=root/f"radio{n}";d.mkdir()
        src=d/"prior"; dst=d/"successor"; actuator=d/"actuator"; back=d/"side"
        shutil.copyfile(base_db,actuator)
        with closing(open_inbox(src)) as c:
            accept(c,wanted,8,"prior")
        # The ACK decoder's trusted binding table maps this exact token
        # from Q to its retained named receipt; no arbitrary opaque clone
        # of the token receives authority in this fixture.
        transfer(src,dst,True);src.unlink()
        with closing(sqlite3.connect(actuator,isolation_level=None)) as c:
            assert report_status(c,Q)=="owed"
            c.execute("DELETE FROM export_scope")
            c.execute("DELETE FROM confirm_scope WHERE peer='prior'")
            c.execute("INSERT INTO confirm_scope VALUES (?,?)",("renewal",Q.key))
        ans=attempt_confirm(actuator,dst,"renewal",now,True) if emitted else False
        assert pay==ans==(emitted and now<=CONFIRM)
        decisions[Evidence(8,True,True,now,arrived=emitted)]=ans
        with closing(sqlite3.connect(actuator)) as c:
            assert report_status(c,Q)==("confirmed" if pay else "owed")
        if emitted and now>CONFIRM:
            # An eventual confirmation is a different allowed outcome
            # after the deadline verdict has already been recorded.
            assert attempt_confirm(actuator,dst,"renewal",now,True,False)
            with closing(sqlite3.connect(actuator)) as c:
                assert report_status(c,Q)=="confirmed"
            with closing(open_inbox(dst)) as c:
                assert get(c,Q).first==8
            assert not decisions[Evidence(8,True,True,now,arrived=True)]
        assert tuple(plant(actuator,"evaluate")[0])==state
        shutil.copyfile(side,back)
        assert plant(back,"apply",1,0,0,0,"direct")==[0,0,-1,2]
    solver=Bridge(Model(decisions))
    for w,paid in decisions.items():
        assert bool(solver.rank(frozenset({Atom(w)}),1))==paid==(w.arrived and w.now<=CONFIRM)

def reference(w):
    return w.custody and w.authority and w.first is not None and w.first<=DELIVERY and w.now<=CONFIRM

def main():
    with TemporaryDirectory() as temporary:
        p=Path(temporary)
        bases=[]
        for i,e in enumerate(PAIRS):
            q=p/f"world{i}";q.mkdir();bases.append(apply_plant(q,e))
        assert bases[0][1:3]==bases[1][1:3]
        assert bases[0][3].value!=bases[1][3].value
        outcomes=[]
        for i,base in enumerate(bases):
            q=p/f"cases{i}";q.mkdir();m=sweep(q,base)
            bridge=Bridge(Model(m))
            for w,ok in m.items():
                v=bridge.rank(frozenset({Atom(w)}),1)
                assert bool(v)==ok==reference(w)
            classes={}
            for w in m:
                label=next(iter(bridge.r.inputs(w)))[0]
                classes.setdefault(label,set()).add(Atom(w))
            for cls in classes.values():
                assert bool(bridge.rank(frozenset(cls),1))==all(reference(a.plant) for a in cls)
            assert sum(m.values())==1
            # Sender sees the same outstanding marker at deadline, while
            # one cell contains an on-time prior acceptance and a late one.
            good=Evidence(8,True,True,10)
            late=Evidence(9,True,True,10)
            pair=frozenset({Atom(good),Atom(late)})
            assert Bridge(Model(m,False)).rank(pair,1) is None
            radio_sweep(q,base)
            outcomes.append(m)
        assert outcomes[0]==outcomes[1]
        print("48 native-actuator/database continuations; bounded bridge and equally informed direct check agree.")
        print("Fresh export revoked, old receiver retired: only timely accepted, qualified migrated receipt and timely authorized confirmation clear sender debt.")
        print("Same terminal/journal, two exact prior effects; duplicate delivery preserves original time and no pulse is reissued.")
    print("Eight selected radio continuations preserve the diagnostic. A one-byte ACK at the last eligible cut fits; an extra byte, path loss, or a late delivery does not clear that deadline.")
    print("Late arrival can settle eventually without changing the deadline verdict or first-acceptance cut.")
    print("Independent side actuator advances in every continuation, including withheld settlement.")
if __name__=="__main__":main()
