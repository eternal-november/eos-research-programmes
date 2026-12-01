"""Proof-plane adapter into the unchanged I1 observable episode dispatcher."""
from local_family_policy_probe import *
from dataclasses import dataclass,replace
from hashlib import sha256
from subprocess import Popen,PIPE
from shutil import copyfile
import json
RDIR=Path(__file__).resolve().parent.parent/"episode_runtime"
sys.path.insert(0,str(RDIR))
import episode as ep

@dataclass(frozen=True)
class State:
    h:tuple
    phase:int=0
    p:tuple=A
    bound:bool=False
    stopped:bool=False
    independent:bool=False
    @property
    def work(self):
        # The source independently guarantees the old diagnostic at cut 1.
        return 7 if self.independent and self.bound and self.p==A else 0
class Model:
    def __init__(self,cut,end):self.contact=cut;self.CUT=end+1
    def menu(self,phase):
        return ("ready",) if not phase else ("send",)+tuple(f"M{x}{y}" for x,y in nodes)
    def dock(self,h,t):
        k,may=h
        # The tested private appointment amendment binds after the first
        # local dispatch. Before that cut the receiver is still at B.
        return F if t>=1 and may and F in adj(k,B) else B
    def actview(self,h,p,stage):
        return tuple(q for q in adj(h[0],p) if not stage or edge(p,q) not in graph_law(h[0],True))
    def view(self,s,mode):
        return (s.bound,s.p,self.actview(s.h,s.p,s.bound))
    def transitions(self,s,a,mode):
        h=s.h;t=s.phase-1
        if a=="ready":return (replace(s,phase=1),) if s.phase==0 else ()
        if t<0 or s.work==7 or t>=self.CUT-1:return ()
        if a=="send":
            if s.bound or s.p==A or t>=self.contact:return ()
            return (replace(s,phase=s.phase+1,bound=visible(h[0],s.p,self.dock(h,t),True)),)
        q=tuple(map(int,a[1:]))
        if q!=s.p and q not in self.actview(h,s.p,s.bound):return ()
        if q in {self.dock(h,t),self.dock(h,t+1)}:return ()
        if not s.bound and t>=self.contact:return ()
        return (replace(s,phase=s.phase+1,p=q,independent=s.independent or t==0),)
def mk(key):
    p,s,t=key
    return "send" if p=="try" else f"M{s[0]}{s[1]}"

def compile_image(H,C,E,scope):
    K=Model(C,E);root=frozenset(State(x) for x in H)
    tree=family_solve(C,E,H)
    if tree is None:return None
    actions={}
    def traverse(S,tree):
        p=next(iter(S)).phase
        if not p:a="ready";aft=(tree,tree)
        else:
            if tree and tree[0][0]=="by_local_map":
                (_,_,_,pairs),=tree
                group={K.view(h,"local")[-1] for h in S}
                assert len(group)==1
                tree=dict(pairs)[next(iter(group))]
            if not tree:
                assert all(s.work==7 for s in S)
                actions[S]="done";return
            (name,target,cut,*args),=tree
            assert cut==p-1
            a=mk((name,target,cut));aft=tuple(args) if name=="try" else (args[0],args[0])
        if S in actions:
            assert actions[S]==a;return
        actions[S]=a
        for Q in ep.cells(K,S,a).values():traverse(Q,aft[0 if all(s.bound for s in Q) else 1])
    traverse(root,tree)
    cutoff=3
    head={};demand=set()
    def dem(S):
        phase=next(iter(S)).phase
        if phase==cutoff:demand.add(S);return
        a=actions[S]
        assert a!="done";head[S]=a
        for q in ep.cells(K,S,a).values():dem(q)
    dem(root)
    tails={}
    for base_ in demand:
        tab={}
        def save(S):
            if S in tab:return
            a=actions[S];tab[S]=ep.Step(-1,a,())
            if a!="done":
                for q in ep.cells(K,S,a).values():save(q)
        save(base_)
        tails[base_]=tab
    def validate(k,S,tab):
        exact=set()
        def check(Q):
            if Q in exact:return
            ep.require(Q in tab,"wrong or omitted source cell")
            exact.add(Q);a=tab[Q].action
            if a=="done":ep.require(all(x.work==7 for x in Q),"old work not met")
            else:
                for z in ep.cells(k,Q,a).values():check(z)
        check(S);ep.require(exact==set(tab),"unused suffix rows")
    pic=ep.close(K,root,head,cutoff,tails,validate,scope)
    if len(tails)>1:
        q,r,*_=tails
        trans=dict(tails);trans[q]=tails[r]
        try:ep.close(K,root,head,cutoff,trans,validate,scope)
        except ep.Reject as e:assert str(e)=="wrong or omitted source cell"
        else:raise AssertionError("swapped sibling admitted")
    return pic

def serve(s):
    for name in ("episode.py","serve_image.py"):
        copyfile(RDIR/name,Path(s)/name)
    return Popen([sys.executable,"-B","serve_image.py"],cwd=s,
                 env={},stdin=PIPE,stdout=PIPE,text=True,bufsize=1)
def play(H,actual,C,E,pic=None,ports=None,closed=False):
    ma=MAZES[actual[0]];r=Radio(1)
    if pic is None:pic=compile_image(H,C,E,"local-family:v1:"+str((H,C,E)))
    if pic is None:return None
    with TemporaryDirectory() as temp:
        db=Path(temp)/"native.sqlite";work=Path(temp)/"frozen";work.mkdir()
        with sqlite3.connect(db) as c:
            c.executescript("""
              create table old_work(tag text primary key);
              create table receiver(x integer,y integer,serial integer);insert into receiver values(4,2,0);
              create table release(cut integer);
              create table handoff(ts integer primary key,serial integer);
              create table panel(ts integer);
              create trigger held before update on receiver when not exists(select 1 from release where cut=1)
                begin select raise(abort,'private grant unsatisfied');end;
              create trigger later before insert on panel when not exists(select 1 from handoff where ts=new.ts)
                begin select raise(abort,'premature physical withdrawal');end;""")
        worker=serve(work)
        def rpc(cmd):
            worker.stdin.write(json.dumps(cmd)+"\n");worker.stdin.flush()
            return json.loads(worker.stdout.readline())
        try:
            assert r.send(".125","A","J",b"Q")[2]==b"Q"
            assert rpc([ep.serialized(pic.scope,pic.nodes).decode(),pic.digest])==["ready"]
            p=A;phase=0;b=B;cust=False;due=None;attempt=0
            def sight(pos,post):
                scene=ma.boxes+((panel(PANEL),) if post else ())
                return tuple(sorted(q for q in nodes if sum(abs(a-b)**2 for a,b in zip(q,pos))==1
                                    and not block(pos,q,scene,R)))
            while True:
                if ports is not None:ports.cut(p,b,phase,cust)
                tag,a=rpc(["select",phase]);assert tag=="accepted",a
                if a=="done":
                    if closed:ports.done(p,cust,E)
                    else:assert cust and p==A and phase-1<=E
                    break
                if not closed and ports is not None and hasattr(ports,"halt") and ports.halt(r,p,b,phase,cust,db,a):
                    assert cust and due<=C
                    with sqlite3.connect(db) as c:
                        assert c.execute("select tag from old_work").fetchall()==[("G",)]
                    return due,phase-1,attempt,pic.digest
                administered=closed and a in ("exchange","export","withhold","home")
                if administered:ports.administer(a,r,p,b,phase,cust,db)
                elif a=="ready":
                    assert phase==0
                    assert rpc(["select",0])==["refused","already dispatched at this cut"]
                    assert rpc(["observe",1,"supplier-id"])==["refused","unqualified observation for current cut"]
                elif a=="send":
                    assert not cust
                    attempt+=1
                    yes=visible(actual[0],p,b,True)
                    packet=r.send(str(4+phase+.125),"J","B",b"Q",not yes)[2]
                    if packet is not None:
                        with sqlite3.connect(db) as c:
                            c.execute("insert into handoff values(?,?)",(phase,int(b==F)))
                        if ports is None:assert r.send(str(4+phase+.5),"B","J",b"K")[2]==b"K"
                        else:ports.ack(r,db,phase,b)
                        with sqlite3.connect(db) as c:c.execute("insert into panel values(?)",(phase,))
                        cust=True;due=phase;assert due<=C
                else:
                    q=tuple(map(int,a[1:]))
                    assert q!=b and (q==p or q in sight(p,cust));p=q
                if phase==1 and F in sight(B,False):
                    # The receiver handles an independent appointment-change
                    # event now, after the courier's first physical choice.
                    with sqlite3.connect(db) as c:
                        if actual[1]:c.execute("insert into release values(1)")
                        try:c.execute("update receiver set x=?,y=?,serial=1",F)
                        except sqlite3.IntegrityError:assert not actual[1]
                        else:b=F
                    assert p!=b
                if phase==1:
                    if ports is None:assert r.send("3.25","Side","Far",b"G")[2]==b"G"
                    else:ports.diagnostic(r,p,b)
                    with sqlite3.connect(db) as c:c.execute("insert into old_work values('G')")
                result=(cust,p,sight(p,cust))
                if closed:result=ports.observe(result)
                assert rpc(["observe",phase+1,result])==["accepted",None]
                phase+=1
            with sqlite3.connect(db) as c:
                assert c.execute("select cut from release").fetchall()==([(1,)] if b==F else [])
                assert c.execute("select tag from old_work").fetchall()==[("G",)]
                assert c.execute("select * from handoff").fetchall()==[(due,int(b==F))]
            if ports is not None and not closed:ports.terminal(r,p,b,phase)
            final_tick=ports.physical_cut if closed else phase-1
            return due,final_tick,attempt,pic.digest
        finally:
            worker.stdin.close();assert worker.wait(timeout=4)==0;worker.stdout.close();r.close()

def check():
    tests=[(tuple((k,True) for k in (0,1,2)),9,31),
           (tuple((k,True) for k in (0,1,2,3)),19,37),
           (((2,False),(2,True)),8,14)]
    n=0
    for H,C,E in tests:
        p=compile_image(H,C,E,"night-held-family:"+str((H,C,E)))
        assert p is not None
        rows=[play(H,h,C,E,p) for h in H]
        assert len({x[-1] for x in rows})==1 and all(y[0]<=C and y[1]<=E for y in rows)
        n+=len(rows)
    assert compile_image(((2,False),(2,True)),7,13,"too-early") is None
    print(n,"native runs through unchanged separately isolated I1 dispatcher")
    print("swapped suffix and untyped observation rejected; private dock amendment after actual first move")
if __name__=="__main__":check()
