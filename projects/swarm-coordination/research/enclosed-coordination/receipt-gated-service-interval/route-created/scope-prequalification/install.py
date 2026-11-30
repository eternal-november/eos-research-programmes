from dataclasses import dataclass,astuple
from functools import lru_cache
from itertools import product
import json,sqlite3,subprocess as sp,sys,tempfile
from pathlib import Path
import episode as E
from game import State,actions,step,done,G,SITES,DOCK
ROOT=Path(__file__).resolve().parent
D=(20,22);H=23
WORST=(0,1)

@dataclass(frozen=True)
class P:
    s:State
    gate:int
    late:int
    o:object=None
    @property
    def phase(self):return self.s.t
    @property
    def stopped(self):return not self.s.safe
    @property
    def work(self):return 7 if done(self.s) else 0

def view(s,o): return astuple(s),o

class System:
    CUT=H
    def __init__(self,boost=-1): self.boost=boost
    def menu(self,t):
        return [("move",p) for p in G]+[("wait",0)]+[(a,k) for a in ("inspect","deposit") for k in (0,1)]
    def transitions(self,q,a,_):
        assert a in actions(q.s,False)
        n,o=step(q.s,q.gate,a,*D,late_off=bool(q.late),boost=self.boost)
        return (P(n,q.gate,q.late,o),)
    def view(self,p,_):return view(p.s,p.o)

@lru_cache(None)
def direct(s,gate,B,boost=-1):
    if done(s):return ("done",0)
    if not s.safe or s.t>=H:return None
    if s.t>=D[0]-1 and not s.delivered&1:return None
    if s.t>=D[1]-1 and not s.delivered&2:return None
    for a in actions(s,False):
        cells={}
        for off in B:
            k=step(s,gate,a,*D,late_off=bool(off),boost=boost)
            cells.setdefault(k,[]).append(off)
        if all(direct(q,gate,tuple(ids),boost) is not None for (q,o),ids in cells.items()):return a
    return None

@lru_cache(None)
def make(s,gate,epoch,boost=-1):
    if direct(s,gate,WORST,boost) is None:return None
    k=System(boost)
    root=frozenset(P(s,gate,off) for off in WORST)
    m={}
    def fill(B):
        if B in m:return
        q=next(iter(B));assert all(z.s==q.s for z in B)
        a=direct(q.s,gate,tuple(sorted(z.late for z in B)),boost)
        assert a
        if a==("done",0): m[B]=E.Step(q.s.t,"done",());return
        m[B]=E.Step(q.s.t,a,())
        for X in E.cells(k,B,a).values():fill(X)
    fill(root)
    def validate(k,b,t):
        assert b==root and b in t
    return E.close(k,root,{},s.t,{root:m},validate,f"cave01-live-qualified-{s.t}/{gate}/{epoch}/{boost}")

def invoke(exe,*args):
    return sp.Popen([exe,*map(str,args)],stdin=sp.PIPE,stdout=sp.PIPE,text=True)
def get(p):return p.stdout.readline().strip()
def send(p,v):print(v,file=p.stdin,flush=True)

def advance(s,a,q,db,received,late,reported,boost=-1):
    act,k=a
    if act=="inspect":
        assert s.p==SITES[k]
        db.execute("INSERT INTO custody VALUES(?,?,NULL)",(k,s.t))
    if act=="deposit":
        assert s.p==DOCK and received=="AB"[k]
        row=db.execute("SELECT release FROM custody WHERE k=?",(k,)).fetchone()
        assert row==(None,)
        db.execute("UPDATE custody SET release=? WHERE k=?",(s.t,k))
        db.execute("UPDATE duties SET todo=2 WHERE k=?",(k+1,))
    elif act not in ("sense",):assert received=="-"
    # Local actuator law reads current capacity only, not later-profile truth.
    if s.t==5:db.execute("UPDATE duties SET todo=1 WHERE k=3")
    power=s.t not in ((4,5) if q else (5,6)) and not (late and s.t==19)
    extra=db.execute("SELECT expected FROM capwork WHERE tick=?",(s.t,)).fetchone()
    actual_boost=s.t if extra else -1
    for serial in range(int(power)*(1+(extra[0] if extra else 0))):
        r=db.execute("SELECT k FROM duties WHERE todo>0 AND due>? ORDER BY due,k LIMIT 1",(s.t,)).fetchone()
        if r:
            db.execute("UPDATE duties SET todo=todo-1 WHERE k=?",r)
            db.execute("INSERT INTO effects VALUES(?,?,?)",(s.t,serial,r[0]))
    n,o=step(s,q,a,*D,late_off=bool(late),boost=actual_boost)
    d=tuple(x[0] for x in db.execute("SELECT todo FROM duties ORDER BY k").fetchall())
    assert d==n.work and power==o[1]
    if act=="sense":assert o[0]==("gate",int(reported))
    return n,o

def run(gate,late,early,shared,cap,drop,epoch,reissued,via,boost=-1,withdraw=False):
    with tempfile.TemporaryDirectory() as w:
        path=Path(w)/"active.db"
        d=sqlite3.connect(path,isolation_level=None)
        d.executescript("""
        CREATE TABLE hold(id PRIMARY KEY, epoch, extra);
        CREATE TABLE capwork(tick PRIMARY KEY, expected);
        CREATE TABLE duties(k PRIMARY KEY,due,todo);
        CREATE TABLE custody(k PRIMARY KEY,created,release);
        CREATE TABLE effects(t, serial,k, PRIMARY KEY(t,serial));
        INSERT INTO hold VALUES (1,0,-1);
        INSERT INTO duties VALUES (0,4,2),(1,20,0),(2,22,0),(3,8,0);
        """)
        if boost!=-1:sp.run([sys.executable,__file__,"reserve",str(path),str(boost)],check=True)
        if epoch and reissued:sp.run([sys.executable,__file__,"rebind",str(path)],check=True)
        sent_epoch=d.execute("SELECT epoch FROM hold WHERE id=1").fetchone()[0]
        n=invoke(str(ROOT/"native"),gate,sent_epoch,shared,cap,drop,early)
        tag,scope,old,side,route_bytes,scope_bytes=get(n).split()
        assert old==side==scope_bytes=="1" and int(route_bytes)==early
        # If not reissued, the genuinely older publication can be delivered
        # before this independent owner change. It still cannot authorize.
        if epoch and not reissued:sp.run([sys.executable,__file__,"rebind",str(path)],check=True)
        s=State()
        if not early:
            send(n,"sense")
            t,received,tag,old,side=get(n).split()
            assert t=="0" and old==side=="1"
            s,_=advance(s,("sense",0),gate,d,received,late,tag,boost)
        d.execute("BEGIN IMMEDIATE")
        v,installed_boost=d.execute("SELECT epoch,extra FROM hold WHERE id=1").fetchone()
        assert installed_boost==boost
        valid=tag!="-" and scope!="-" and int(scope)==v
        # Knowing the installed source scope does not select actual late loss.
        g=int(tag) if valid else -1
        assert not valid or g==gate
        I=make(s,g,v,installed_boost) if valid and via=="installed" else None
        qualifies=valid and (I is not None if via=="installed" else direct(s,g,WORST,installed_boost) is not None)
        d.commit()
        first=None;escaped=False
        p=None;B=WORST;rows=[]
        if I:
            p=invoke(sys.executable,"-B",str(ROOT/"serve_image.py"))
            def request(obj):
                send(p,json.dumps(obj));return json.loads(get(p))
            assert request([E.serialized(I.scope,I.nodes).decode(),I.digest])==["ready"]
        while s.t<H and not done(s):
            if withdraw and s.t==18:
                sp.run([sys.executable,__file__,"withdraw",str(path)],check=True)
            if qualifies and not escaped:
                if p:
                    answer=request(["select",s.t]);assert answer[0]=="accepted"
                    a=tuple(answer[1])
                else:
                    a=direct(s,g,B,installed_boost)
                    assert a
            else:
                track={43:39,39:9,9:4,4:0}
                assert s.p in (43,39,9,4,0)
                a=("move",track[s.p]) if s.p in track else ("wait",0)
            if first is None:first=a
            cmd=("AB"[a[1]] if a[0]=="deposit" else "wait")
            send(n,cmd)
            t,received,reported,old,side=get(n).split()
            assert int(t)==s.t and old==side=="1"
            q,o=advance(s,a,gate,d,received,late,reported,boost)
            if qualifies and not escaped:
                possible=tuple(z for z in B if step(s,g,a,*D,late_off=bool(z),boost=installed_boost)==(q,o))
                if p:assert (request(["observe",q.t,view(q,o)])[0]=="accepted")==bool(possible)
                if possible:B=possible
                else:escaped=True
            rows.append((s.t,a,q.p,o))
            s=q
        if p:
            if not escaped: assert request(["select",s.t])==["accepted","done"]
            p.stdin.close();assert p.wait(timeout=5)==0
        send(n,"end");assert n.wait(timeout=5)==0
        effects=d.execute("SELECT k,COUNT(*) FROM effects GROUP BY k ORDER BY k").fetchall()
        custody=d.execute("SELECT k,created,release FROM custody ORDER BY k").fetchall()
        d.close()
        assert s.p==0 and (0,2) in effects and (3,1) in effects
        assert escaped==withdraw
        assert done(s)==(qualifies and not escaped)
        if withdraw:
            assert len(custody)==2 and custody[0][-1]==18 and custody[1][-1] is None
            assert (1,1+int(not late)) in effects
    return valid,qualifies,first,s.t,custody,effects,rows,escaped

def main():
    total=0
    # Cap/receiver changes or opposed evidence revisions are separate
    # sources; do not retime the same modeled trajectory to force a pass.
    cases=[
        (0,4,0,0,1), # shared=0 cap4 drop=0 epoch0 fresh
        (1,4,0,0,1),(1,5,0,0,1),
        (0,4,1,0,1),(0,4,2,0,1),
        (0,4,0,1,0),(0,4,0,1,1),
    ]
    for gate,late,early,case in product(range(2),range(2),range(2),cases):
        a=(gate,late,early,*case)
        u=run(*a,"installed");v=run(*a,"direct")
        assert u==v
        sh,cap,drop,epoch,fresh=case
        legal=(not sh or cap==5) and drop!=1 and (not early or drop!=2) and (epoch==0 or fresh)
        assert u[0]==legal and u[1]==(legal and (early or gate))
        if u[1]: assert len(u[4])==2 and all(z[-1] is not None for z in u[4])
        if gate and not early and case==cases[0]:assert u[2]==("move",39) and u[3]<=22
        total+=2
    root,_=step(State(),0,("sense",0),*D)
    assert [i for i in range(23) if direct(root,0,WORST,i)]==[18]
    for slot,late in product((17,18,20),range(2)):
        a=(0,late,0,0,4,0,0,1)
        u=run(*a,"installed",boost=slot);v=run(*a,"direct",boost=slot)
        assert u==v and u[1]==(slot==18)
        total+=2
    for late in range(2):
        a=(0,late,0,0,4,0,0,1)
        u=run(*a,"installed",boost=18,withdraw=True);v=run(*a,"direct",boost=18,withdraw=True)
        assert u==v and u[1] and u[-1]
        total+=2
    print(f"{total} matched live dispatcher/direct executions without a future-outage bit")
    print("paid route acquisition: expanded scope admissible only in class 1; first action uses 43->39 and ends by 22")
    print("separate pre-cut route supplier admits both classes under both failure realizations")
    print("same receive cap 4 blocks the extra scope byte after owed work; cap 5, separate receiver, or fresh scope restore admissibility")
    print("paid class 0 can instead qualify with one extra modeled quantum, only at slot 18 among all single-slot allocations")
    print("out-of-scope reserve withdrawal after qualification refuses positive mission credit, despite first receipt; original egress and side obligations survive")
    print("stale/erased cue and physically infeasible scope refuse new positive credit; old effects and graph egress remain")
if __name__=="__main__":
    if sys.argv[1:2]==["rebind"]:
        q=sqlite3.connect(sys.argv[2],isolation_level=None)
        q.execute("UPDATE hold SET epoch=1 WHERE id=1");q.close()
    elif sys.argv[1:2]==["reserve"]:
        q=sqlite3.connect(sys.argv[2],isolation_level=None)
        slot=int(sys.argv[3]);q.execute("BEGIN IMMEDIATE")
        q.execute("INSERT INTO capwork VALUES(?,1)",(slot,))
        q.execute("UPDATE hold SET extra=? WHERE id=1",(slot,))
        q.commit();q.close()
    elif sys.argv[1:2]==["withdraw"]:
        q=sqlite3.connect(sys.argv[2],isolation_level=None);q.execute("BEGIN IMMEDIATE")
        q.execute("DELETE FROM capwork")
        q.execute("UPDATE hold SET extra=-1,epoch=epoch+1 WHERE id=1")
        q.commit();q.close()
    else:main()
