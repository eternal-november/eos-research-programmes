"""Selected native warehouse transitions at SQLite-owned dispatch cuts."""
import json, os, sqlite3, subprocess, sys, tempfile
from pathlib import Path
from dataclasses import dataclass
from functools import lru_cache
from collections import deque

HERE=Path(__file__).resolve()
SRC, BRIDGE=map(lambda s: Path(s).resolve(),sys.argv[1:3])
sys.path[:0]=[str(SRC),str(BRIDGE)]
import isolated as iso
import motion_journal as j
from bridge import Atom, Bridge, Move, Edge
n=iso.load_native(SRC/"native_source.py")
F=n.Action.FORWARD.value
NO=n.Action.NOOP.value
ACT={"origin":0,"queue":1,"near":2,"far":3,"side":4,"blocked":5}
TARGET={"origin":(2,1),"queue":(2,2),"near":(2,2),"far":(2,3),"side":(3,4)}
STEPS={"idle":(),"serve_q":("queue",),"o_near":("near",),"o_far":("far",),
       "blocked":("blocked",),"origin":("origin",)}
OPS=("idle","serve_q","o_near","o_far")

def world(log):
    w=iso.make(n,False)
    w.shelfs=[]; w.goals=[]; w.request_queue=[]
    n.Agent.counter=0
    pts=((1,1,n.Direction.RIGHT),(1,2,n.Direction.RIGHT),
         (3,2,n.Direction.LEFT),(4,3,n.Direction.LEFT),
         (4,4,n.Direction.LEFT),(2,0,n.Direction.DOWN))
    w.agents=[n.Agent(x,y,d,0) for x,y,d in pts]; w.n_agents=len(pts)
    w._recalc_grid()
    for step in log:
        n.step(w,[F if k in step else NO for k in ACT])
    return w

def snapshot(log):
    w=world(log)
    return tuple((a.x,a.y) for a in w.agents)

@dataclass(frozen=True)
class S:
    queued:bool
    log:tuple=()
    credits:tuple=()
    epoch:int=0
    def t(self):return len(self.log)

@lru_cache(None)
def advance(s,op):
    assert op in STEPS
    if op=="blocked":
        assert s.t()==0 and s.epoch==0
    elif op=="origin":
        if s.epoch!=0: return None
    elif s.epoch!=1:
        return None
    paid=dict(s.credits)
    if op=="serve_q" and (not s.queued or "Q" in paid):return None
    if op.startswith("o_") and "O" in paid:return None
    actors=STEPS[op]+(("side",) if s.t()==1 else ())
    pre=snapshot(s.log)
    log=s.log+(actors,)
    after=snapshot(log)
    for k in actors:
        i=ACT[k]
        if pre[i]==after[i]:return None
        if k in TARGET and after[i]==TARGET[k]:
            key={"queue":"Q","near":"O","far":"O","origin":"O","side":"D"}[k]
            assert key not in paid
            paid[key]=(s.t()+1,k,*after[i])
    return S(s.queued,log,tuple(sorted(paid.items())),
             1 if op=="blocked" else s.epoch)

def pay(s,limit):
    got=dict(s.credits)
    return ("D" in got and got["D"][0]==2 and "O" in got
            and got["O"][0]<=limit and (not s.queued or ("Q" in got and got["Q"][0]==2)))

def still_possible(s):
    got=dict(s.credits)
    return s.t()<2 or (("D" in got) and (not s.queued or "Q" in got))

class Rules:
    def __init__(self,limit,observe):
        self.limit=limit
        self.observe=observe
    def label(self,s):
        # Observed executed poses, receipts and grants. The extra bit, if
        # enabled, is the separately qualified owner dispatch view.
        return (s.t(),s.epoch,snapshot(s.log),s.credits,
                (s.queued and "Q" not in dict(s.credits)) if self.observe else None)
    def inputs(self,s):return ((self.label(s),s),)
    def moves(self,s):return [Move(op,True) for op in OPS if advance(s,op) is not None]
    def condition(self,s):return s.epoch==1
    def end(self,s):return pay(s,self.limit)
    def edge(self,s,m):
        p=advance(s,m.effect)
        return () if p is None or not still_possible(p) else (Edge(p,False,True),)

def direct(cell,limit):
    # Independent full-path enumeration on the source transition relation:
    # first successful cut, canonical lexical tie breaking as in Bridge.
    q=deque([((),cell)])
    while q:
        path,g=q.popleft()
        if all(pay(s,limit) for s in g):return path
        if not g or g[0].t()>=limit:continue
        for op in sorted(OPS):
            es=tuple(advance(s,op) for s in g)
            if all(e is not None and still_possible(e) for e in es):
                q.append((path+(op,),es))
    return None

def db(p):
    d=sqlite3.connect(p,isolation_level=None)
    d.row_factory=sqlite3.Row
    d.execute("pragma journal_mode=wal")
    d.execute("pragma synchronous=full")
    return d

def init(p):
    with db(p) as d:
        d.executescript("""
        CREATE TABLE epoch(e INT NOT NULL);
        INSERT INTO epoch VALUES(0);
        CREATE TABLE queue(id TEXT PRIMARY KEY, owner TEXT, issued_epoch INT, status TEXT);
        CREATE TABLE motion(t INT PRIMARY KEY, op TEXT, actors TEXT, poses TEXT);
        CREATE TABLE credit(id TEXT PRIMARY KEY, tick INT, body TEXT);
        """)
    # Independent coordinator journal. It never owned the effect queue.
    with db(str(p)+".coord") as d:
        d.executescript("CREATE TABLE owed(id TEXT PRIMARY KEY, grant_id INT); INSERT INTO owed VALUES('O',0);")

def source_state(d):
    log=tuple(tuple(json.loads(r["actors"])) for r in d.execute("select actors from motion order by t"))
    rs=list(d.execute("select * from queue"))
    assert all(tuple(r) in (("Q","plant-local",0,"released"),("Q","plant-local",0,"executed")) for r in rs)
    cred=tuple((r["id"],tuple(json.loads(r["body"]))) for r in d.execute("select * from credit order by id"))
    assert bool(rs and rs[0]["status"]=="executed")==("Q" in dict(cred))
    return S(bool(rs),log,cred,d.execute("select e from epoch").fetchone()[0])

def call(p,*args,wait=True):
    r=subprocess.run([sys.executable,"-B",str(HERE),str(SRC),str(BRIDGE),*map(str,args),str(p)],
                     capture_output=True,text=True)
    if wait:
        assert r.returncode==0,r.stderr
        return json.loads(r.stdout)
    assert (r.returncode,r.stdout)==(86,""),(r.returncode,r.stdout,r.stderr)
    return [r.returncode,r.stdout]

def worker(p,op,*args):
    with db(p) as d:
        d.execute("begin immediate")
        s=source_state(d)
        if op=="restart":
            assert not s.log and not s.queued
            if args==("present",):
                d.execute("insert into queue values('Q','plant-local',0,'released')")
            d.commit()
            os._exit(86)  # separate process, after release, before reply
        if op=="view":
            with db(str(p)+".coord") as c:
                local=[list(x) for x in c.execute("select * from owed")]
            return [s.t(),s.epoch,snapshot(s.log),s.credits,local]
        if op=="qualify":
            assert args==("plant-local",)
            return [s.t(),s.epoch,s.queued and "Q" not in dict(s.credits)]
        if op=="run":
            act,epoch,cut,scope=args
            if (s.epoch,s.t())!=(int(epoch),int(cut)):return ["stale",s.t()]
            if scope!="plant-local":return ["unqualified",s.t()]
            if act=="owner_step":
                # Same delegated instruction; the resource owner resolves
                # pending Q and commits the selected effect in this transaction.
                act="serve_q" if s.queued and "Q" not in dict(s.credits) else "o_near"
            nexts=advance(s,act)
            if nexts is None:return ["unperformed",s.t()]
            pose=snapshot(nexts.log)
            d.execute("insert into motion values(?,?,?,?)",
                      (nexts.t(),act,j.enc(nexts.log[-1]),j.enc(pose)))
            for key,body in nexts.credits:
                if key in dict(s.credits):continue
                d.execute("insert into credit values(?,?,?)",(key,body[0],j.enc(body)))
                if key=="Q":
                    assert d.execute("update queue set status='executed' where id='Q' and status='released'").rowcount==1
            d.execute("update epoch set e=?",(nexts.epoch,))
            d.commit()
            return ["applied",nexts.t(),pose,nexts.credits]
        if op=="audit":
            return [list(map(list,d.execute("select * from queue"))),
                    list(map(list,d.execute("select * from motion order by t"))),
                    list(map(list,d.execute("select * from credit order by tick,id")))]
        raise ValueError(op)

def issue(p,args):
    return call(p,"run",*args)

def observed(s,limit):
    return Rules(limit,True).label(s)

def launch(p,case):
    init(p)
    exit_seen=call(p,"restart",case,wait=False)
    seen0=call(p,"view")
    assert issue(p,("blocked",0,0,"plant-local"))[0]=="applied"
    assert issue(p,("origin",0,1,"plant-local"))==["stale",1]
    assert issue(p,("origin",1,1,"plant-local"))==["unperformed",1]
    seen1=call(p,"view")
    return (exit_seen,seen0,seen1)

def exact(s,scope,p,act):
    got=issue(p,(act,s.epoch,s.t(),scope))
    assert got[0]=="applied",got
    new=advance(s,act)
    assert j.enc(got[1:])==j.enc([new.t(),snapshot(new.log),new.credits]),(new,got)
    return new

def positive(p,case,arm):
    symptom=launch(p,case)
    hypotheses=frozenset(Atom(advance(S(q),"blocked")) for q in (False,True))
    limit=4
    rules=Rules(limit,True); bridge=Bridge(rules)
    assert bridge.rank(hypotheses,3)==3
    assert issue(p,("serve_q",1,1,"remote"))==["unqualified",1]
    if arm=="delegate":
        # The coordinator never requests the Q observation. It has
        # delegation at this cut and only learns what actually ran.
        got=issue(p,("owner_step",1,1,"plant-local"))
        assert got[:2]==["applied",2]
        observed_credits={k:tuple(v) for k,v in got[3]}
        assert "D" in observed_credits
        assert ("Q" in observed_credits)==(case=="present")
        if "Q" in observed_credits:
            s=advance(advance(S(True),"blocked"),"serve_q")
            s=exact(s,"plant-local",p,"o_far")
            s=exact(s,"plant-local",p,"o_far")
        else:
            s=advance(advance(S(False),"blocked"),"o_near")
        assert dict(s.credits)=={k:tuple(v) for k,v in got[3]} | {
            k:v for k,v in s.credits if v[0]>got[1]}
    else:
        qview=call(p,"qualify","plant-local")
        live=call(p,"view")
        obs=[l for l in bridge.observations(hypotheses)
             if [l[0],l[1],l[-1]]==qview and
                j.enc(l[:4])==j.enc(live[:4])]
        assert len(obs)==1
        cell=bridge.observations(hypotheses)[obs[0]]
        a,=cell
        s=a.plant
        assert (case=="present")==s.queued
        support=hypotheses
        while not pay(s,limit):
            if arm=="context":
                h=limit-s.t()
                assert bridge.rank(support,h) is not None
                m,next_set=bridge.choose(support,h,rules.label(s))
                act=m.effect
            else:
                suffix=direct((s,),limit)
                assert suffix
                act=suffix[0]
            s=exact(s,"plant-local",p,act)
            if arm=="context":
                assert s in (x.plant for x in next_set)
                support=next_set
    assert pay(s,limit)
    queue, motions, credits=call(p,"audit")
    assert [r[0] for r in queue]==(["Q"] if s.queued else [])
    if queue:assert queue[0][3]=="executed"
    return symptom,(queue,motions,credits),dict(s.credits)

def check():
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp)
        runs={(case,arm):positive(root/f"{case}-{arm}",case,arm)
              for case in ("present","absent") for arm in ("context","direct","delegate")}
        assert len({j.enc(v[0]) for v in runs.values()})==1
        for case in ("present","absent"):
            c,d,g=(runs[case,k] for k in ("context","direct","delegate"))
            assert c==d==g
            print(j.enc((case,c[2])))
        for case in ("absent","present"):
            p=root/f"blind-{case}"
            launch(p,case)
            assert issue(p,("o_near",1,1,"plant-local"))[:2]==["applied",2]
            assert issue(p,("serve_q",1,2,"plant-local"))==["unperformed",2]
            rows=call(p,"audit")
            assert {r[0] for r in rows[2]}=={"D","O"}
            assert rows[0]==([] if case=="absent" else [["Q","plant-local",0,"released"]])
        raw=tuple(advance(S(q),"blocked") for q in (False,True))
        for lim in (2,3,4):
            h=lim-1
            a,b=raw
            opts=tuple(direct((x,),lim) for x in raw)
            transparent=Bridge(Rules(lim,True)).rank(frozenset(map(Atom,raw)),h)
            opaque=Bridge(Rules(lim,False)).rank(frozenset(map(Atom,raw)),h)
            assert opaque is None and direct(raw,lim) is None
            assert (transparent is not None)==all(x is not None for x in opts)
            assert opts[0]==("o_near",)
            assert opts[1]==(("serve_q","o_far","o_far") if lim==4 else None)
            print(j.enc(("deadline",lim,opts,transparent,opaque)))
        print("six positive owner/direct/context runs share restart symptom; two blind negative-control runs")

if __name__=="__main__":
    if len(sys.argv)==3:check()
    else:
        op,*args,p=sys.argv[3:]
        print(j.enc(worker(Path(p),op,*args)))
