"""Use the unchanged image compiler at a named earned reserve crossing."""
from dataclasses import dataclass,replace
from itertools import product
from tempfile import TemporaryDirectory
from pathlib import Path
import os,sys,sqlite3,subprocess,json
from episode import close,cells,Step,serialized
from paired import Pipe

@dataclass(frozen=True)
class Case:
    phase:int
    old:int
    spare:bool
    work:int=0
    stopped:bool=False

class Kernel:
    CUT=2
    def view(self,s,k):
        return ("charged",s.old,"spare",s.spare) if s.phase==1 else ("terminal",7)
    def menu(self,p):return ("close-old",) if p==0 else ("main","spare")
    def transitions(self,s,a,k):
        if s.phase==0 and a=="close-old":return (replace(s,phase=1),)
        if s.phase==1 and ((a=="main" and s.old==0) or (a=="spare" and s.old==1 and s.spare)):
            return (replace(s,phase=2,work=7),)
        return ()

def oracle(r):
    if r[0]!="charged":return "no"
    return "main" if r[1]==0 else "spare" if r[3] else "no"

def mint():
    k=Kernel();B=frozenset(Case(0,d,g) for d,g in product((0,1),(False,True)) if d==0 or g)
    suffixes={}
    for C in cells(k,B,"close-old").values():
        ok={a for a in k.menu(1) if all(k.transitions(w,a,"qualified") for w in C)}
        assert len(ok)==1
        a=next(iter(ok))
        suffixes[C]={C:Step(1,a,()),**{u:Step(2,"done",()) for u in cells(k,C,a).values()}}
    def audit(k,C,S):
        assert all(S[C].action==oracle(k.view(x,"local")) for x in C)
    return close(k,B,{B:"close-old"},1,suffixes,audit,"attributed-reserve-resumption")

def rpc(p,v):
    print(json.dumps(v),file=p.stdin,flush=True)
    return json.loads(p.stdout.readline())

def revisions(path,right):
    subprocess.run([sys.executable,"-B","-c",
        "import sqlite3,sys;c=sqlite3.connect(sys.argv[1]);c.execute('update sponsor set affirmed=?',(int(sys.argv[2]),));c.commit()",str(path),str(int(right))],check=True)

def run(im,k,allow,witness,online,revoke=False):
    with TemporaryDirectory() as t:
        path=Path(t)/"sponsor"
        with sqlite3.connect(path) as c:
            c.executescript("""
               create table sponsor(id text primary key,q int,affirmed int);
               insert into sponsor values ('spare',1,0);
               create table old_hold(n int, phase text);
               insert into old_hold values(1,'held');
            """)
        # Simulated independently owning authorization source: actual
        # separate process commits its permission; sender receipt != grant.
        revisions(path,allow)
        r=Pipe(1);p=None
        try:
            if not online:
                p=subprocess.Popen([sys.executable,"-B","serve_image.py"],text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
                assert rpc(p,[serialized(im.scope,im.nodes).decode(),im.digest])==["ready"]
                assert rpc(p,["select",0])==["accepted","close-old"]
            kid=os.fork()
            if kid==0:
                assert r.read(f"queue {k} 0.125 A B 4f 1")==["queued"]
                os._exit(71)
            assert os.waitstatus_to_exitcode(os.waitpid(kid,0)[1])==71
            assert r.read("close old")==["closed","old"]
            assert r.read("drain 0.25")==["drained"]
            assert r.read("1.5 A Far 47 0")==["1","1","47","1","1"]
            assert r.read("inspect")==["physical","1","1","1.5","1"]
            charge=None
            if witness:
                tag,name,n=r.read("total old");assert [tag,name]==["total","old"]
                charge=int(n)
                assert charge==int(k=="old") # only the evaluator can see k
            with sqlite3.connect(path) as c:
                q,a=c.execute("select q,affirmed from sponsor").fetchone()
                assert q==1 and type(a) is int
            obs=("charged",charge,"spare",bool(a)) if charge is not None else ("unqualified",)
            if online:result=oracle(obs)
            else:
                z=rpc(p,["observe",1,obs])
                result=rpc(p,["select",1])[1] if z[0]=="accepted" else "no"
            propose=result
            if revoke:revisions(path,False)
            if result=="spare":
                with sqlite3.connect(path) as c:
                    c.execute("begin immediate")
                    q,permit=c.execute("select q,affirmed from sponsor").fetchone()
                    if (q,permit)!=(1,1):result="no"
                    else:c.execute("update sponsor set q=0")
            if result!="no":
                with sqlite3.connect(path) as c:
                    n,phase=c.execute("select n,phase from old_hold").fetchone()
                    assert n==1 and phase=="held"
                    if result=="main":
                        assert charge==0
                        c.execute("update old_hold set phase='authorized-reuse',n=0")
                    else:
                        assert result=="spare" and charge==1
                        c.execute("update old_hold set phase='spent',n=0")
                sender="A" if result=="main" else "Private"
                assert r.read(f"2.75 {sender} B 4f 0")==["1","1","4f","1","1"]
                if p is not None:
                    assert rpc(p,["observe",2,("terminal",7)])==["accepted",None]
                    assert rpc(p,["select",2])==["accepted","done"]
            elif p is not None and propose=="spare":
                assert rpc(p,["observe",2,("current-source-refusal",)])[:1]==["refused"]
            with sqlite3.connect(path) as c:
                q=c.execute("select q from sponsor").fetchone()[0]
            assert q==int(result!="spare")
            assert propose==oracle(obs) and result==("no" if revoke and propose=="spare" else propose)
            return result,q
        finally:
            r.close()
            if p is not None:
                p.stdin.close();assert p.wait(timeout=4)==0;p.stdout.close()

if __name__=="__main__":
    im=mint()
    for k,a,w in product(("old","survey"),(False,True),(False,True)):
        expected=run(im,k,a,w,False)
        assert expected==run(im,k,a,w,True)
        print(k,a,w,*expected)
    for k in ("old","survey"):
        result=run(im,k,True,True,False,revoke=True)
        assert result==run(im,k,True,True,True,revoke=True)
        assert result==("no" if k=="old" else "main",1)
    print("20 actual same-procedure/native matched paths incl post-proposal scope change")
