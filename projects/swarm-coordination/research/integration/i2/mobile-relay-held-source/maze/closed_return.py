"""Bind nominal departure and qualified refusal to one checked episode image."""
from return_handoff import *
from dataclasses import dataclass,replace

HOME="complete-at-home"
RELAY_DONE="complete-via-refuge"
PENDING_GRANT="owed-no-grant"
PENDING_PROOF="owed-no-proof"

# Finite declared source envelope. Each row is held-in, not a selected
# field event, and names the current independently owned port powers.
CASES=((0,"absent",0,0,0),(1,"held",1,0,0),(1,"fresh",1,0,0),
       (1,"fresh",1,1,0),(1,"fresh",1,0,1),(1,"fresh",1,1,1),
       (1,"fresh",0,0,0),(1,"absent",0,0,0))

def grade(got,auth):
    return RELAY_DONE if got and auth else (PENDING_PROOF if auth else PENDING_GRANT)

@dataclass(frozen=True)
class ClosedState:
    h:tuple
    base:State
    stage:str="drive"
    packet:bool=False
    grant:bool=False
    terminal:str=""
    @property
    def phase(self):return self.base.phase
    @property
    def stopped(self):return self.base.stopped
    @property
    def work(self):
        return 7 if self.terminal and self.base.bound and self.base.independent else 0

class ContractPort:
    """Offline source law. It does not run inside serve_image.py."""
    CUTOFF=3
    CUT=18
    def __init__(self):self.base=Model(8,14)
    def menu(self,phase):return self.base.menu(phase)+("exchange","export","withhold","home")
    def stop(self,s):
        return bool(s.h[0] and s.base.bound and s.base.p==REFUGE)
    def view(self,s,mode):
        x=self.base.view(s.base,mode)
        return x+(self.stop(s),s.stage,s.packet,s.grant,s.terminal)
    def transitions(self,s,a,mode):
        x=s.base;stage=s.stage
        if s.terminal:return ()
        if stage=="drive" and a=="exchange":
            if not self.stop(s):return ()
            _,kind,ok,rev,extended=s.h
            p=(kind!="fresh" or not ok or bool(rev) or bool(extended))
            g=kind=="held" or (kind=="fresh" and bool(ok) and (not rev or bool(extended)))
            return (replace(s,base=replace(x,phase=x.phase+1),stage="offered",packet=p,grant=g),)
        if stage=="offered":
            want=grade(s.packet,s.grant)
            if a!=("export" if want==RELAY_DONE else "withhold"):return ()
            return (replace(s,base=replace(x,phase=x.phase+1),stage="graded",terminal=want),)
        if stage=="drive" and a=="home":
            if x.work!=7:return ()
            return (replace(s,base=replace(x,phase=x.phase+1),stage="graded",terminal=HOME),)
        if stage!="drive" or self.stop(s):return ()
        return tuple(replace(s,base=y) for y in self.base.transitions(x,a,mode))

def compile_closed():
    K=ContractPort()
    root=frozenset(ClosedState(c,State(h)) for h,c in product(H,CASES))
    tree=family_solve(8,14,H);assert tree is not None
    rows={}
    def transit(S,tree):
        x=next(iter(S));p=x.phase
        assert len({(s.stage,s.terminal,K.stop(s)) for s in S})==1
        if x.terminal:a="done";branches=None
        elif x.stage=="offered":
            assert len({grade(s.packet,s.grant) for s in S})==1
            a="export" if grade(x.packet,x.grant)==RELAY_DONE else "withhold";branches=(None,None)
        elif K.stop(x):a="exchange";branches=(None,None)
        elif not p:a="ready";branches=(tree,tree)
        else:
            if tree and tree[0][0]=="by_local_map":
                (_,_,_,f),=tree
                sig={K.base.view(s.base,"local")[-1] for s in S};assert len(sig)==1
                tree=dict(f)[next(iter(sig))]
            if not tree:a="home";branches=(None,None)
            else:
                (name,q,t,*args),=tree;assert t==p-1
                a=mk((name,q,t));branches=tuple(args) if name=="try" else (args[0],args[0])
        if S in rows:
            assert rows[S]==a;return
        rows[S]=a
        if branches is not None:
            for Q in ep.cells(K,S,a).values():
                transit(Q,branches[0 if all(s.base.bound for s in Q) else 1])
    transit(root,tree)
    head={};front=set()
    def visit(Q):
        if next(iter(Q)).phase==K.CUTOFF:front.add(Q);return
        if Q not in head:
            head[Q]=rows[Q]
            for u in ep.cells(K,Q,rows[Q]).values():visit(u)
    visit(root)
    def subtree(Q):
        dst={}
        def f(U):
            if U in dst:return
            a=rows[U];dst[U]=ep.Step(-1,a,())
            if a!="done":
                for T in ep.cells(K,U,a).values():f(T)
        f(Q);return dst
    T={Q:subtree(Q) for Q in front}
    def validate(k,Q,tab):
        seen=set()
        def f(U):
            if U in seen:return
            ep.require(U in tab,"wrong or missing local cell")
            seen.add(U);a=tab[U].action
            if a=="done":
                ep.require(all(s.work==7 and s.terminal in (HOME,RELAY_DONE,PENDING_GRANT,PENDING_PROOF) for s in U),"unqualified terminal")
                for s in U:
                    ep.require((s.terminal==HOME and s.base.p==A)
                        or (s.base.p==REFUGE and K.stop(s) and s.terminal==grade(s.packet,s.grant)),
                        "terminal does not match source qualification")
                return
            for V in ep.cells(k,U,a).values():f(V)
        f(Q);ep.require(seen==set(tab),"unused suffix")
    pic=ep.close(K,root,head,K.CUTOFF,T,validate,"cave-closed-source-v1")
    Q,tab=next(iter(T.items()))
    bad=dict(tab)
    X=next(U for U in tab if any(s.stage=="offered" and not(s.packet and s.grant) for s in U))
    for action,why in (("export","action not total"),("done","unqualified terminal")):
        bad[X]=ep.Step(-1,action,())
        try:
            other=dict(T);other[Q]=bad
            ep.close(K,root,head,K.CUTOFF,other,validate,"cave-closed-source-v1")
        except ep.Reject as e:assert str(e)==why
        else:raise AssertionError("unqualified terminal or export installed")
    return pic

class ClosedReturn(ReturnPort):
    def __init__(self,db,*options):
        super().__init__(db,*options)
        self.stage="drive";self.packet=False;self.permission=False;self.grade="";self.physical_cut=0
        self.carried=None
        with sqlite3.connect(self.actor) as c:
            c.execute("create table terminal(outcome text, old_receipt integer, independent integer, refuge integer, still_owed integer)")
    def observe(self,pre):
        cust,p,_=pre
        return pre+(bool(cust and p==REFUGE and self.stop),self.stage,self.packet,self.permission,self.grade)
    def administer(self,a,r,p,b,phase,cust,db):
        assert cust
        with sqlite3.connect(db) as c:
            old,=c.execute("select serial from handoff").fetchone()
            assert c.execute("select tag from old_work").fetchone()==("G",)
        if a=="exchange":
            self.physical_cut=phase-1
            self.carried=self.exchange(r,p,b,phase,cust,db)
            with sqlite3.connect(self.actor) as c:
                q=c.execute("select proof from relay_received").fetchone()
                self.permission=bool(c.execute("select 1 from send_grant where who='P'").fetchone())
            assert q==((self.carried[0],) if self.carried is not None else None)
            self.packet=q is not None
            self.stage="offered"
            return
        if a=="home":
            assert p==A and not self.stop and self.stage=="drive"
            self.physical_cut=phase-1
            self.terminal(r,p,b,phase)
            self.grade=HOME
        else:
            assert self.stage=="offered"
            local=grade(self.packet,self.permission)
            assert a==("export" if local==RELAY_DONE else "withhold")
            if a=="export":self.export(r,p,b,phase,self.carried)
            self.grade=local
        self.stage="graded"
        with sqlite3.connect(self.actor) as c:
            settled=bool(c.execute("select 1 from survey_close").fetchone())
            assert settled==(self.grade in (HOME,RELAY_DONE))
            actual=c.execute("select proof from old_history").fetchone()
            assert actual==((17+old,) if settled else None)
            # The source-side exact receipt survives even where the surface
            # has no evidence of its identity. Do not fill a missing readout.
            c.execute("insert into terminal values(?,?,?,?,?)",
                      (self.grade,actual[0] if actual else None,1,int(p==REFUGE),int(not settled)))
    def done(self,p,cust,end):
        assert cust and self.physical_cut<=end and (p==A or p==REFUGE and self.stop)
        assert self.stage=="graded" and self.grade
        with sqlite3.connect(self.actor) as c:
            z=c.execute("select * from terminal").fetchall()
            assert len(z)==1 and z[0][0]==self.grade and z[0][2:]==(1,int(p==REFUGE),
                int(self.grade in (PENDING_GRANT,PENDING_PROOF)))
            assert (z[0][1] is None)==bool(z[0][-1])

def check():
    pic=compile_closed()
    grades=set()
    with TemporaryDirectory() as d:
        for i,(h,case) in enumerate(product(H,CASES)):
            port=ClosedReturn(Path(d)/f"effect-{i}.sqlite",*case)
            x=play(H,h,8,14,pic,port,closed=True)
            assert x[0]<=8 and x[1]<=14
            port.finish()
            grades.add(port.grade)
    assert grades=={HOME,RELAY_DONE,PENDING_GRANT,PENDING_PROOF}
    print("one checked episode for 16 native return traces; explicit success, safe pending authority, safe pending copy")
    print("separate physical cut, image step, and native receive epochs; forged export branch rejected")
if __name__=="__main__":check()
