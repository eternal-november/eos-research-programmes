"""Install conditional branches via the unchanged #1152 proof/dispatcher boundary."""
from dataclasses import dataclass, replace
from itertools import product
from pathlib import Path
import json,subprocess,sys
from functools import lru_cache
from episode import close,cells,Step,serialized
from run import masks
END=(0,1)
ROUTES=("C","P")
SHAPE=(END,(2,),END)

@dataclass(frozen=True)
class World:
    truth:int
    scope:int
    noise:int
    phase:int=0
    work:int=0
    stopped:bool=False # verifier convention: unsafe cell, not the plant stop

class Model:
    CUT=3
    def menu(self,phase):return (("collect",),ROUTES,("audit:0","audit:1"),())[phase]
    def view(self,w,_):
        early=tuple(w.truth^bool(w.noise&(1<<j)) for j in (0,1))
        if w.phase==1:return early, ((2,0) if w.scope==0 else (0,2))
        if w.phase==2:
            return (tuple(tuple(w.truth^bool(w.noise&(1<<(2*t+j))) for j in range(len(q))) for t,q in enumerate(SHAPE)),((4,),(5,),(4,)),(0,0))
        if w.phase==3:return ("settled",)
        return ()
    def transitions(self,w,a,_):
        if w.phase==0 and a=="collect":return (replace(w,phase=1,work=0),)
        if w.phase==1 and a==ROUTES[w.scope]:return (replace(w,phase=2,work=5),)
        if w.phase==2 and a==f"audit:{w.truth}":return (replace(w,phase=3,work=7),)
        return ()

def propose(k,B):
    phase=next(iter(B)).phase
    if phase==3:return "done"
    for a in k.menu(phase):
        if all(k.transitions(s,a,"qualified") for s in B):return a
    raise AssertionError("no common continuation")

def tail(k,B):
    out={}
    def assign(C):
        action=propose(k,C)
        out[C]=Step(next(iter(C)).phase,action,())
        if action!="done":
            for x in cells(k,C,action).values():assign(x)
    assign(B)
    return out

def validate(k,B,s):
    assert s==tail(k,B)

@lru_cache(None)
def image():
    k=Model()
    root=frozenset(World(b,s,f) for b,s,f in product((0,1),(0,1),masks(SHAPE,1)))
    start={root:"collect"}
    tails={c:tail(k,c) for c in cells(k,root,"collect").values()}
    result=close(k,root,start,1,tails,
                 validate,
                 "r5-effective-middle/current-binding/qual-delivery/v1")
    return serialized(result.scope,result.nodes).decode(),result.digest

class Client:
    def __init__(self):
        self.proc=subprocess.Popen([sys.executable,"-B",str(Path(__file__).with_name("serve_image.py"))],
                                   stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        self.send(image());assert self.recv()==["ready"]
    def send(self,x):print(json.dumps(x),file=self.proc.stdin,flush=True)
    def recv(self):return json.loads(self.proc.stdout.readline())
    def ask(self,*x):
        self.send(x);status,r=self.recv();assert status=="accepted",(x,r)
        return r
    def close(self):
        self.proc.stdin.close()
        assert self.proc.wait(timeout=4)==0
        self.proc.stdout.close()

if __name__=="__main__":
    blob,sha=image()
    assert blob and sha
    fake=Client()
    try:
        assert fake.ask("select",0)=="collect"
        fake.send(("observe",1,((0,1),None)))
        assert fake.recv()[0]=="refused"
    finally:fake.close()
    fake=Client()
    try:
        assert fake.ask("select",0)=="collect"
        fake.ask("observe",1,((0,1),(2,0)))
        assert fake.ask("select",1)=="C"
        fake.send(("observe",2,(((0,1),(),(0,1)),((4,),(5,),(4,)),(0,0))))
        assert fake.recv()[0]=="refused"
    finally:fake.close()
    print("unchanged installed cursor rejects missing binding and missing middle witness at their respective cuts")
