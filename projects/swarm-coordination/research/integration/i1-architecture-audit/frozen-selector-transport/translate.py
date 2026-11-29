"""Interpret an observed bridge cell as an input to the frozen selector."""
from dataclasses import dataclass
from pathlib import Path
import os, hashlib, json
from types import ModuleType
from collections import defaultdict
import builtins

EXPECTED={
    "controller.py":"51af78257f4c5ea51910db4ee9f8e74fcbe5e158",
    "search.py":"20daa25ce5d8f12ec2da350e6186096fbd85eb1a",
}
FILES=Path(os.environ["I1_PINNED_ROOT"])/"native"
log=Path(os.environ["I1_SELECTOR_TRACE"])
def code(name):
    path=FILES/name
    data=path.read_bytes()
    assert hashlib.sha1(f"blob {len(data)}\0".encode()+data).hexdigest()==EXPECTED[name]
    return compile(data,str(path),"exec")
SEARCH=code("search.py")
CONTROL=code("controller.py")

@dataclass(frozen=True)
class Decision:
    support:frozenset
    label:object
    phase:int
    work:int
    stopped:bool=False

def make_module(key,src,dep,val):
    env=ModuleType(key)
    imp=builtins.__import__
    def import_(name,*a,**kw):
        return val if name==dep else imp(name,*a,**kw)
    env.__dict__["__builtins__"]=dict(vars(builtins),__import__=import_)
    exec(src,env.__dict__)
    return env

def wrap(Baseline):
    class FrozenBridge(Baseline):
        def __init__(self,rules):
            super().__init__(rules)
            # Separate auditor; neither its choices nor computed ranks are
            # accessible to the frozen policy functions or source adapter.
            self.reference=Baseline(rules)
        def rank(self,support,horizon):
            kind=type(self.r).__name__
            if not support: raise ValueError("empty source support")
            if all(a.switched and self.r.end(a.plant) for a in support):
                assert self.reference.rank(support,horizon)==0
                return 0
            if horizon==0 or any(not tuple(self.r.inputs(a.plant)) for a in support):
                assert self.reference.rank(support,horizon) is None
                return None
            cells=self.observations(support)
            alphabet=tuple(sorted({m for cell in cells.values()
                                   for a in cell for m in self.r.moves(a.plant)},key=repr))
            def transitions(node,action,grade):
                if node.work==7 or node.stopped:return ()
                for src in node.support:
                    assert set(self.r.moves(src.plant))<=set(alphabet)
                    if action not in self.r.moves(src.plant):return ()
                post=self.advance(node.support,action)
                if not post:return ()
                step=node.phase+1
                if all(a.switched and self.r.end(a.plant) for a in post):
                    # Terminal label ignored. The native state has already
                    # fulfilled the selector's bounded terminal predicate.
                    return (Decision(post,None,step,7),)
                if any(not tuple(self.r.inputs(a.plant)) for a in post):return ()
                return tuple(Decision(cell,label,step,0)
                             for label,cell in self.observations(post).items())
            native=ModuleType("source_interpretation")
            native.CUT=horizon
            native.menu=lambda t:alphabet
            native.transitions=transitions
            native.view=lambda node,mode:node.label
            search=make_module("fixed_search",SEARCH,"native",native)
            ctl=make_module("fixed_controller",CONTROL,"search",search)
            planned={}
            ranks=[]
            for label,cell in cells.items():
                entry=frozenset({Decision(cell,label,1,0)})
                act=ctl.selector("source","declared",horizon)(entry)
                if act is None:
                    assert self.reference.rank(support,horizon) is None
                    return None
                post=self.advance(cell,act)
                assert post is not None
                k=next(i for i in range(1,horizon+1)
                       if search.make("source","declared",i)(entry))
                assert act==ctl.selector("source","declared",k)(entry)
                ranks.append(k)
                planned[label]=(act,post)
            rank=max(ranks)
            assert self.reference.rank(support,horizon)==rank
            for label,q in planned.items():
                assert self.reference.choose(support,horizon,label)==q
            with log.open("a") as f:
                f.write(json.dumps([kind,horizon,rank,len(planned)])+"\n")
            self.policy[support,horizon]=planned
            return rank
        def choose(self,support,horizon,label):
            if (support,horizon) not in self.policy:
                assert self.rank(support,horizon) is not None
            return self.policy[support,horizon][label]
    return FrozenBridge
