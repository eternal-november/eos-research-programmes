"""Model support from native broker tables and a staged motion source."""
from dataclasses import dataclass,replace
from functools import cache
from itertools import product
from pathlib import Path
from subprocess import check_output,run
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import json,sys
import same_pose as w
from episode import cells,close,Reject

D=Path(__file__).resolve().parent
def process(name,*a):
    args=[str(x) for x in a]
    return check_output(([str(D/name)] if name=="radio/cutoff" else
        [sys.executable,"-B",str(D/name)])+args,text=True).strip()

@cache
def broker(token,pose):
    visible,*nums=process("radio/cutoff",token,pose).split()
    side,tx,rx,side_rx=map(int,nums)
    assert side==1 and side_rx==4 and tx==int(token!="-") and rx==int(visible!="-")
    return visible,side,tx,rx,side_rx

def spec(q,seq):
    old=[2] if q.old=="entered" else []
    ins=[]
    for t,a in enumerate(seq,8):
        if a=="entrant":old.append(t)
        if a=="inspect":ins.append(t)
    cutoff=signal(q)[0]
    if len(old)>1 or len(ins)>1:return False
    if cutoff!="-":
        if seq and old not in ([2],[8]):return False
        if len(seq)>=4 and not (len(ins)==1 and ins[0]<=11):return False
    elif any(a!="idle" for a in seq[:4]):return False
    return True

@cache
def motion(h,s,o,seq):
    native=w.prefix(h,s,o)
    for t,a in enumerate(seq,8):
        try:r=w.apply(native,a)
        except AssertionError:return False
        if r!=t:return False
    return True

def signal(q):
    token={"entered":"e","fenced":"f"}[q.old] if q.bound and not q.lost else "-"
    return broker(token,q.pose)

@dataclass(frozen=True)
class State:
    phase:int
    heading:object
    shelf:bool
    old:str
    bound:bool
    pose:int
    lost:bool
    seq:tuple=()
    stopped:bool=False
    work:int=0

class Source:
    CUT=13
    def __init__(self,strict=False):self.strict=strict
    def menu(self,t):
        if 8<=t<=11:return ("idle","inspect","entrant","turn-clear","leave")
        return {7:("await-cutoff",),12:("cross",),13:("independent",)}.get(t,())
    def view(self,q,mode):
        if q.phase==8:
            p=signal(q)[0]
            return ("cutoff",8) if p=="-" else ("old-entry",{"e":"entered","f":"fenced"}[p],2)
        return "applied"
    def transitions(self,q,a,mode):
        if a not in self.menu(q.phase):return ()
        t=q.phase+1
        if t==8:return (replace(q,phase=t),)
        s=q.seq+(a,)
        if not spec(q,s) or not motion(q.heading,q.shelf,q.old,s):return ()
        if t==14 and self.strict and signal(q)[0]=="-":return ()
        return (replace(q,phase=t,seq=s,work=7 if t==14 else 0),)

def solver(k):
    @cache
    def choose(B):
        t=next(iter(B)).phase
        if t==14:return {B:SimpleNamespace(action="done")} if all(x.work==7 for x in B) else None
        for a in k.menu(t):
            if any(not k.transitions(s,a,"qualified") for s in B):continue
            parts=[choose(c) for c in cells(k,B,a).values()]
            if all(parts):return {B:SimpleNamespace(action=a),**{c:v for p in parts for c,v in p.items()}}
        return None
    return choose

def verify(k,root,suffix):
    seen=set()
    def visit(B):
        if B in seen:return
        seen.add(B)
        if B not in suffix:raise Reject("missing actual history")
        a=suffix[B].action
        if a=="done":
            if any(x.phase!=14 or x.work!=7 for x in B):raise Reject("outstanding required reaction")
        else:
            if a not in k.menu(next(iter(B)).phase):raise Reject("source menu mismatch")
            for c in cells(k,B,a).values():visit(c)
    visit(root)
    if set(suffix)!=seen:raise Reject("unrelated history in suffix")

def direct(k,B):
    starts=set()
    for seq in product(*(k.menu(t) for t in range(8,14))):
        if all(spec(q,seq) and motion(q.heading,q.shelf,q.old,seq) for q in B):
            starts.add(seq[0])
    return starts

def replay(image,k,q):
    with TemporaryDirectory() as d,w.serve(image) as wire:
        plant=Path(d)/"plant"; issuer=Path(d)/"publisher"
        assert w.source(plant,"prepare",q.heading,str(int(q.shelf)))=="queued"
        assert (w.source(plant,"apply","old-entry","normal") if q.old=="entered" else
                w.source(plant,"fence","old-entry"))==q.old
        if q.lost:
            p=run([sys.executable,"-B",str(D/"duty_source.py"),str(issuer),"issue-exit","1",str(plant)],
                  capture_output=True)
            assert p.returncode==73 and not p.stdout and not p.stderr
            token="-"
        else:
            token=json.loads(process("duty_source.py",issuer,"issue",int(q.bound),plant))
        assert wire("select",7)==["accepted","await-cutoff"]
        visible,*raw=process("radio/cutoff",token,q.pose).split()
        side,tx,rx,side_rx=map(int,raw)
        receipt=("cutoff",8) if visible=="-" else ("old-entry",{"e":"entered","f":"fenced"}[visible],2)
        assert wire("observe",8,receipt)==["accepted",None]
        actual=w.prefix(q.heading,q.shelf,q.old)
        actions=[]
        for t in range(8,14):
            result,a=wire("select",t)
            assert result=="accepted" and w.apply(actual,a)==t
            actions.append(a)
            assert wire("observe",t+1,"applied")==["accepted",None]
        assert wire("select",14)==["accepted","done"]
        assert side==1 and side_rx==4 and actions[-2:]==["cross","independent"]
        # The receiver view does not contain sender accounting or issuer commitment.
        # The audit reads those separately from a named pre-cut ledger and the native trace.
        id,owed,deadline,issued=json.loads(process("duty_source.py",issuer,"audit"))
        assert id=="old-entry" and deadline==8 and owed==q.bound
        assert (issued==token) if not q.lost else (token=="-" and issued in ("e","f"))
        assert tx==int(token!="-") and rx==int(visible!="-")
        grade=("fulfilled" if owed and rx else "breach" if owed else "out-of-scope")
        assert spec(q,tuple(actions))
        if grade=="fulfilled":
            paid=[2] if q.old=="entered" else []
            paid.extend(t for t,a in enumerate(actions,8) if a=="entrant")
            assert paid in ([2],[8]) and any(a=="inspect" for a in actions[:4])
        else:
            assert actions[:4]==["idle"]*4
        return grade,(receipt,tuple(actions),rx,side_rx),tx

def main():
    k=Source()
    root=frozenset(State(7,h,s,o,b,p,l) for (h,s),o,b,p,l in
                   product(w.SUPPORT,("entered","fenced"),(False,True),(900,2000),(False,True))
                   if b or not l)
    c=cells(k,root,"await-cutoff")
    assert sorted(len(b) for b in c.values())==[4,4,40]
    parts={b:solver(k)(b) for b in c.values()}
    assert all(parts.values())
    c8={k.view(next(iter(b)),"local") for b in parts}
    assert c8=={("cutoff",8),("old-entry","entered",2),("old-entry","fenced",2)}
    assert all(parts[b][b].action in direct(k,b) for b in parts)
    image=close(k,root,{root:"await-cutoff"},8,parts,verify,"native-cutoff-physical-and-audit")
    results=[replay(image,k,q) for q in sorted(root,key=repr)]
    assert [sum(r[0]==x for r in results) for x in ("fulfilled","breach","out-of-scope")]==[8,24,16]
    # Equal complete projected receiver traces include the chosen actions,
    # principal and independent receive debit. Issuer's debit is not local.
    def traces(grade):return {(v,t) for x,v,t in results if x==grade}
    assert {v for v,_ in traces("breach")}=={v for v,_ in traces("out-of-scope")}
    assert {t for _,t in traces("breach")}=={0,1} and {t for _,t in traces("out-of-scope")}=={0}
    assert traces("out-of-scope") < traces("breach"), "whole transport trace alone may hide breach"
    assert sum(r[0]=="breach" and r[2]==0 for r in results)==16
    try:close(Source(strict=True),root,{root:"await-cutoff"},8,parts,verify,"overclaim")
    except Reject:pass
    else:raise AssertionError("failed published duty counted as timely")
    print("One certified image, 48 native broker and physical-motion histories: 8 full, 24 delivery breaches, 16 unpromised.")
    print("A real issuer exit after durable issue can hide the breach even from full transport accounting.")
    print("All 48 preserve the crossing, the independent native move and the separate four-byte radio report.")
    print("Same-information staged enumeration agrees; unconditional service certificate rejects.")
if __name__=="__main__":main()
