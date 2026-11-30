"""Compile the surviving audit, with a distinct output for an unsettled duty."""
from itertools import product
from dataclasses import dataclass,replace
from functools import lru_cache
from episode import close,cells,Step,serialized
from install import Client as Base

DOM=(0,1,2)
SHAPES=((0,1),(0,),(0,1)),((0,1),(1,),(0,1))
PAID=((4,),(5,),(4,))
STOP=(0,0)

def histories(alias):
    """Proof side only. Source support generated from whole-cut fault histories."""
    shape=SHAPES[alias]
    out=set()
    for truth,*domain_seq in product((0,1),DOM,DOM,DOM):
        if sum(a!=b for a,b in zip(domain_seq,domain_seq[1:]))>1:continue
        eligible=[(c,j) for c,row in enumerate(shape) for j,key in enumerate(row)
                  if key==domain_seq[c]]
        for change in product((False,True),repeat=len(eligible)):
            wrong={p for p,b in zip(eligible,change) if b}
            wire=tuple(tuple((key,truth^int((c,j) in wrong))
                       for j,key in enumerate(row)) for c,row in enumerate(shape))
            out.add((truth,wire))
    return out

@dataclass(frozen=True)
class World:
    truth:int
    wire:tuple
    phase:int=0
    work:int=0
    stopped:bool=False

class Kernel:
    CUT=2
    def view(self,w,g):
        return (w.wire,PAID,STOP) if w.phase==1 else ("disposed",)
    def menu(self,phase):
        return ("review",) if phase==0 else ("audit:0","audit:1","hold")
    def transitions(self,w,a,g):
        if w.phase==0 and a=="review":return (replace(w,phase=1),)
        if w.phase==1 and (a=="hold" or a==f"audit:{w.truth}"):
            # This is the *review capsule*'s disposition obligation, not
            # a claim that the global old report is settled on a hold.
            return (replace(w,phase=2,work=7),)
        return ()

def mint(k,B):
    truthset={w.truth for w in B}
    action="hold" if len(truthset)>1 else f"audit:{next(iter(truthset))}"
    tail={B:Step(1,action,())}
    for x in cells(k,B,action).values():tail[x]=Step(2,"done",())
    return tail

def validate(k,B,s):assert s==mint(k,B)

@lru_cache(None)
def image(alias):
    k=Kernel()
    root=frozenset(World(b,o) for b,o in histories(alias))
    prefix={root:"review"}
    suffix={b:mint(k,b) for b in cells(k,root,"review").values()}
    p=close(k,root,prefix,1,suffix,validate,f"i1-capture-recut/paired-alias-{alias}/v1")
    return serialized(p.scope,p.nodes).decode(),p.digest

class Capsule(Base):
    def __init__(self,alias):
        # Use the unchanged subprocess binary and protocol from install.py;
        # initialize it with the newly verified, scope-specific image bytes.
        import subprocess,sys
        from pathlib import Path
        self.proc=subprocess.Popen([sys.executable,"-B",str(Path(__file__).with_name("serve_image.py"))],
                                   stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        self.send(image(alias))
        assert self.recv()==["ready"]

def mutation_tests():
    z=Capsule(0)
    try:
        z.ask("select",0)
        malformed=((((0,0),(1,1)),((1,0),),((0,0),(1,1))),PAID,STOP)
        z.send(("observe",1,malformed))
        assert z.recv()[0]=="refused"
    finally:z.close()
    print("capsule refusing a mismatched actual source rejects before issuing a write")

if __name__=="__main__":mutation_tests()
