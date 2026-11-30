"""Proof-side finite native/algebra correspondence, not distributed execution."""
from pathlib import Path
from itertools import product
from types import ModuleType
from dataclasses import dataclass,replace
from hashlib import sha256,sha1
import builtins

R=Path(__file__).resolve().parent
LIFE={"n":0,"b":2,"a":3}
@dataclass(frozen=True)
class Profile:
    old:str
    hold:int
    shared:int
    loses:int
    cap:int
    due:int
    tail:int
    after:int
    @property
    def paid(self):return self.old!="pending-loss"
    @property
    def q(self):
        p={2:"b",3:"a"}[self.hold] if self.paid and not self.loses else "n"
        return p,int(self.old=="pending-ok")+int(self.shared and p!="n"),self.cap,self.due,self.tail
@dataclass(frozen=True)
class State:
    world:Profile
    phase:int=1
    work:int=0
    stopped:bool=False
    decision:int=-1
    posted:int=0

def worlds():
    s=product(("history","pending-ok","pending-loss"),(2,3),(0,1),(0,1),(4,5),(2,3),
              ((0,1),(1,0),(1,1)))
    return tuple(Profile(*a,*v) for *a,v in s)

def happens(w,cut):
    # The prior ledger has aged when the actual late send is attempted.
    # A transported byte is not a completed application.
    signal,debt,c,d,x=w.q
    if not (cut and cut+(not w.after)<=min(d,LIFE[signal]) and
            4+(debt if cut==2 else 0)<=c):
        return 0
    return cut+int(not w.after)

def make():
    source=ModuleType("native")
    source.CUT=2
    source.menu=lambda t:("observe-quote",) if t==1 else (2,3,0)
    source.view=lambda s,m:s.world.q if s.phase==2 else (s.world.paid,s.decision,s.posted,True) if s.phase==3 else None
    def advance(s,a,m):
        if s.phase==1:return (replace(s,phase=2),) if a=="observe-quote" else ()
        if s.phase!=2:return ()
        # Positive and containment have separate, source-declared predicates.
        # Zero action satisfies the contract only where the stronger floor
        # is impossible within this qualified cut and tail budget.
        signal,debt,cap,due,tail=s.world.q
        legal={c for c in (2,3) if c+tail<=min(due,LIFE[signal]) and
               4+(debt if c==2 else 0)<=cap}
        if (legal and a not in legal) or (not legal and a!=0):return ()
        t=happens(s.world,a)
        return (replace(s,phase=3,decision=a,posted=t,work=7 if bool(t)==bool(legal) else 0),)
    source.transitions=advance
    original=builtins.__import__
    p=R/"yard/search.py"
    data=p.read_bytes()
    assert sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()=="20daa25ce5d8f12ec2da350e6186096fbd85eb1a"
    scope=ModuleType("typed_yard")
    scope.__dict__["__builtins__"]={**vars(builtins),"__import__":
        lambda n,*a,**k:source if n=="native" else original(n,*a,**k)}
    exec(compile(data,str(p),"exec"),scope.__dict__)
    return scope,frozenset(State(w) for w in worlds())
