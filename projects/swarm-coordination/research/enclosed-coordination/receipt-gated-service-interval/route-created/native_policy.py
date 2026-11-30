from dataclasses import dataclass,astuple
from functools import lru_cache
from pathlib import Path
import json,sqlite3,sys,subprocess as sp,tempfile
from itertools import product
import episode as E
from game import *
ROOT=Path(__file__).resolve().parent
D=(20,22); H=23
W=(0,1)

def readout(s,o):return (astuple(s),o)

@dataclass(frozen=True)
class P:
    s:State
    w:int
    o:object=None
    @property
    def phase(self):return self.s.t
    @property
    def stopped(self):return not self.s.safe
    @property
    def work(self):return 7 if done(self.s) else 0

class Model:
    CUT=H
    def transitions(self,p,a,_):
        assert a in actions(p.s,True)
        s,o=step(p.s,p.w,a,*D)
        return (P(s,p.w,o),)
    def menu(self,t):
        return [("move",q) for q in G]+[("sense",0),("wait",0)]+[(a,k) for a in ("inspect","deposit") for k in (0,1)]
    def view(self,p,_):return readout(p.s,p.o)

def image():
    ok,M,_=synth(W,*D,H,True,True)
    assert ok
    k=Model();root=frozenset(P(State(),w) for w in W)
    a,children=M[State(),W]
    assert a==("sense",0)
    suffix={}
    def build(B,bs):
        s=next(iter(B)).s
        ids=tuple(sorted(x.w for x in B))
        assert all(p.s==s for p in B)
        if done(s):
            bs[B]=E.Step(s.t,"done",())
            return
        a,c=M[s,ids];bs[B]=E.Step(s.t,a,())
        for vs,Q in E.cells(k,B,a).items():
            build(Q,bs)
    for Q in E.cells(k,root,a).values():
        child={};build(Q,child);suffix[Q]=child
    def verify(k,B,pi):
        assert all(p.s.t==1 for p in B)
        assert B in pi
    return E.close(k,root,{root:a},1,suffix,verify,"cave01-projection-releases-v1")

def direct(s,possible,d,h,probe,late_off=False):
    # Solve the same finite partial-information domain online from the
    # currently observed state. Model transition is shared by contract.
    @lru_cache(None)
    def solve(s,P):
        if done(s):return ("done",0)
        if not s.safe or s.t==h:return None
        if s.t>=d[0]-1 and (s.delivered&1)==0:return None
        if s.t>=d[1]-1 and (s.delivered&2)==0:return None
        for a in actions(s,probe):
            new={}
            for w in P:
                v=step(s,w,a,*d,late_off=late_off)
                new.setdefault(v,[]).append(w)
            if all(solve(z,tuple(ids)) is not None for (z,_),ids in new.items()):
                return a
        return None
    return solve(s,possible)

def read(h,action):
    print(action,file=h.stdin,flush=True)
    return h.stdout.readline().split()

def native_run(I,world,loss,impl):
    B=W;s=State();escaped=False;fail=""
    n=sp.Popen([str(ROOT/"native"),str(world),str(loss)],stdin=sp.PIPE,stdout=sp.PIPE,text=True)
    proof=None
    if impl=="installed":
        proof=sp.Popen([sys.executable,"-B",str(ROOT/"serve_image.py")],stdin=sp.PIPE,stdout=sp.PIPE,text=True)
        def request(x):return json.loads(" ".join(read(proof,json.dumps(x))))
        assert request([E.serialized(I.scope,I.nodes).decode(),I.digest])==["ready"]
    with tempfile.TemporaryDirectory() as temp:
        db=sqlite3.connect(Path(temp)/"ledger.db",isolation_level=None)
        db.executescript("""
        CREATE TABLE records(k PRIMARY KEY, acquire, receipt);
        CREATE TABLE actuator(t PRIMARY KEY, duty);
        CREATE TABLE duties(id PRIMARY KEY, cutoff, work);
        INSERT INTO duties VALUES (0,4,2),(1,20,0),(2,22,0),(3,8,0);
        """)
        outputs=[]
        while s.t<=H:
            if done(s):
                if proof:assert request(["select",s.t])==["accepted","done"]
                break
            if s.t==H:break
            if escaped:
                route={43:39,39:9,9:4,4:0}
                a=("move",route[s.p]) if s.p in route else ("wait",0)
                assert s.p in (43,39,9,4,0)
            elif proof:
                v=request(["select",s.t]);assert v[0]=="accepted"
                a=tuple(v[1])
            else:
                a=direct(s,B,D,H,True)
                assert a
            act,k=a
            cmd=("AB"[k] if act=="deposit" else "sense" if act=="sense" else "wait")
            t,received,old,side,debit=read(n,cmd)
            assert int(t)==s.t and old==side=="1"
            if act=="inspect":
                assert s.p==SITES[k]
                db.execute("INSERT INTO records VALUES(?,?,NULL)",(k,s.t))
            if act=="deposit":
                assert s.p==DOCK
                proof_acq=db.execute("SELECT acquire,receipt FROM records WHERE k=?",(k,)).fetchone()
                assert proof_acq and proof_acq[1] is None
                if received==cmd:db.execute("UPDATE records SET receipt=? WHERE k=?",(s.t,k))
                else:assert received=="-" and debit!="0"
            nxt,obs=step(s,world,a,*D,loss=int(act=="deposit" and received!=cmd),late_off=loss==3)
            if act=="sense":
                obs=(("gate",int(received)) if received!="-" else ("unavailable",),obs[1])
            # Independent effect-side local scheduler: consuming current
            # resource and arrived receipts, not the proof's work summary.
            power=s.t not in ((4,5) if world else (5,6)) and not (loss==3 and s.t==19)
            db.execute("BEGIN IMMEDIATE")
            if s.t==5:db.execute("UPDATE duties SET work=1 WHERE id=3")
            if act=="deposit" and received==cmd:
                db.execute("UPDATE duties SET work=2 WHERE id=?",(k+1,))
            if power:
                q=db.execute("SELECT id FROM duties WHERE work>0 AND cutoff>? ORDER BY cutoff,id LIMIT 1",(s.t,)).fetchone()
                if q:
                    db.execute("UPDATE duties SET work=work-1 WHERE id=?",q)
                    db.execute("INSERT INTO actuator VALUES(?,?)",(s.t,q[0]))
            db.commit()
            current=tuple(z[0] for z in db.execute("SELECT work FROM duties ORDER BY id").fetchall())
            assert current==nxt.work and power==obs[1]
            outputs.append((s.t,s.p,a,nxt.p,obs,nxt.paid))
            if not escaped:
                expected=[]
                for w in B:
                    v=step(s,w,a,*D)
                    if v==(nxt,obs):expected.append(w)
                if proof:
                    ans=request(["observe",nxt.t,readout(nxt,obs)])
                    assert (ans[0]=="accepted")==bool(expected)
                if expected:B=tuple(expected)
                else:
                    escaped=True
                    fail="scope-observation"
            s=nxt
        rows=tuple(db.execute("SELECT k,acquire,receipt FROM records ORDER BY k").fetchall())
        work=tuple(db.execute("SELECT duty,COUNT(*) FROM actuator GROUP BY duty ORDER BY duty").fetchall())
        db.close()
    print("end",file=n.stdin,flush=True);assert n.wait(timeout=4)==0
    if proof:proof.stdin.close();assert proof.wait(timeout=4)==0
    assert s.p==0 and s.paid&9==9 and (0,2) in work and (3,1) in work
    if loss==0:assert done(s) and all(row[2] is not None for row in rows)
    elif loss==1:assert escaped and rows==() and not done(s)
    elif loss==2:assert escaped and len(rows)==2 and rows[0][2] is None and not done(s)
    else:
        assert escaped and len(rows)==2 and all(row[2] is not None for row in rows)
        assert s.delivered==3 and not done(s) and s.work[1]>0
        assert [x[2] for x in rows]==[18,19]
        # The exact retained physical windows yield a violated interval.
        assert sum(usable(t,world) and t!=19 for t in range(18,22)) == 3
        assert sum(2 for _,_,r in rows if r>=18)==4
    return fail,s,rows,work,outputs

def main():
    outside={x for edge in EDGES for x in edge}-CORE
    comps=0
    while outside:
        u=outside.pop();seen={u};contacts=set()
        while seen:
            v=seen.pop()
            for a,b in EDGES:
                if a!=v and b!=v:continue
                z=b if a==v else a
                if z in CORE:contacts.add(z)
                if z in outside:outside.remove(z);seen.add(z)
        assert len(contacts)<=1
        comps+=1
    print(f"published projection checked against {comps} offgraph components")
    I=image()
    outcomes=[]
    for h in (21,22,23,24,25):
        row=[synth(q,*D,h,allowed)[0] for q,allowed in
             [((0,),False),((1,),False),(W,False),(W,True)]]
        assert [bool(direct(State(),q,D,h,allowed)) for q,allowed in
                [((0,),False),((1,),False),(W,False),(W,True)]]==row
        outcomes.append(row)
    assert outcomes==[[False,True,False,False],[True,True,False,False]]+[[True,True,False,True]]*3
    for w in W:
        s,_=step(State(),w,("sense",0),*D)
        # Scope is changed after the original sensing prefix. Under this
        # retained prefix, only one arm can independently replan with a
        # truthful early warning; neither actual test received that warning.
        assert bool(direct(s,(w,),D,H,False,late_off=True))==bool(w)
    for k,e in product(W,range(4)):
        a=native_run(I,k,e,"installed")
        q=native_run(I,k,e,"direct")
        assert a==q
    print("20 exact frontier decisions: each known case feasible by 22, common full service with qualified early cue at 23")
    print("16 complete native/direct and frozen-dispatcher replays with custody and egress scored separately")
    print("charged erased release retains the carried report; old and side duties plus fallback egress remain in scope")
    print("one unqualified later actuator loss leaves both native receipts present but processing owed; feasibility after the sensing prefix depends on timely changed availability evidence")
if __name__=="__main__":main()
