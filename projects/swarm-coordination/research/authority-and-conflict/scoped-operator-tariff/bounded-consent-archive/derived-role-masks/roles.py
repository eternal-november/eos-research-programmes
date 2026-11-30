"""Pinned PyCasbin role graph, not a deployed Enforcer, persistence adapter or API."""
from pathlib import Path
from itertools import product
from functools import lru_cache
import sys,types
# Use the pinned subpackage without importing unrelated Enforcer dependencies.
root=types.ModuleType("casbin")
root.__path__=[str(Path(__file__).resolve().parent/"role/casbin")]
sys.modules["casbin"]=root
from casbin.rbac.default_role_manager.role_manager import RoleManager

N=16
U=(1<<N)-1
BULK=tuple(range(4))
FINE=(4,5)
OPS=BULK+FINE
NULL=-1

def target(i):
    if i in BULK:return ("owner",f"group{i}")
    return ("group1",f"veto{i}")

class Graph:
    def __init__(self,alternate=False):
        self.rm=RoleManager(max_hierarchy_level=8)
        self.links=set()
        def add(a,b):
            self.rm.add_link(a,b)
            self.links.add((a,b))
        for i in BULK:
            add("owner",f"group{i}")
        for i in range(N):
            add(f"group{i//4}",f"veto{i}")
        for i in BULK:add("A",f"edit{i}")
        add("B","successor")
        for i in FINE:add("fine",f"edit{i}")
        if alternate:
            # Alternative path leaves veto 4 in force under a child edit.
            self.introduce_alternate()

    def introduce_alternate(self):
        for edge in (("group1","alternate4"),("alternate4","veto4")):
            assert edge not in self.links
            self.rm.add_link(*edge)
            self.links.add(edge)

    def active(self):
        return sum(1<<i for i in range(N) if self.rm.has_link("owner",f"veto{i}"))
    def powers(self,actor):
        return tuple(i for i in OPS if self.rm.has_link(actor,f"edit{i}"))
    def actuate(self,actor,i):
        if i not in self.powers(actor) or target(i) not in self.links:
            return False
        self.rm.delete_link(*target(i))
        self.links.remove(target(i))
        return True
    def change_charter(self):
        assert not self.rm.has_link("B","fine")
        self.rm.add_link("successor","fine")
        self.links.add(("successor","fine"))

def independent_reach(edges,src,dst):
    seen={src}
    todo=[src]
    while todo:
        cur=todo.pop()
        if cur==dst:return True
        nxt={b for a,b in edges if a==cur}-seen
        seen|=nxt
        todo.extend(nxt)
    return False

def independent_mask(graph):
    return U^sum(1<<i for i in range(N) if independent_reach(graph.links,"owner",f"veto{i}"))

def actual(alternate,extend,a,b,new_credible=True):
    graph=Graph(alternate)
    cuts=[independent_mask(graph)]
    assert graph.active()==U
    first=graph.actuate("A",a)
    if first and extend and new_credible:graph.change_charter()
    cuts.append(U^graph.active())
    second=graph.actuate("A" if b in BULK else "B",b)
    cuts.append(U^graph.active())
    assert cuts[-1]==independent_mask(graph)
    return tuple(cuts),first,second

@lru_cache(None)
def allowed(alternate,extend):
    return tuple(sorted({
        actual(alternate,extend,a,b)[0][-1] for a,b in
        product((NULL,*BULK),(NULL,*BULK,*(FINE if extend else ())))}))

def hull(s,context):
    out=U
    for mask in context:
        if not s&~mask:out&=mask
    return out

@lru_cache(None)
def classes(context):
    return tuple(sorted({hull(b,context) for b in range(U+1)}))

def encode(mode,mask,context):
    if mode=="full":return mask.to_bytes(2,"big")
    return classes(context).index(hull(mask,context)).to_bytes(1,"big")

@lru_cache(None)
def preimage(context,code):
    retained=classes(context)[code]
    return tuple(s for s in range(U+1) if hull(s,context)==retained)

def verdict(mode,bytes_,mask,context):
    if bytes_ is None:return "missing"
    value=int.from_bytes(bytes_,"big")
    if mode=="full":return "yes" if not value&~mask else "no"
    if mode=="direct":
        observed={not s&~mask for s in preimage(context,value)}
        return "unknown" if len(observed)==2 else "yes" if True in observed else "no"
    h=classes(context)[value]
    if not h&~mask:return "yes"
    return "unknown" if hull(h&mask,context)==h else "no"

def check():
    count=0
    for alternate,extend in product((False,True),repeat=2):
        masks=allowed(alternate,extend)
        assert len(classes(masks))<=256
        for s in range(U+1):
            h=hull(s,masks)
            assert all(bool(m&h==h)==bool(m&s==s) for m in masks)
            count+=len(masks)
        print(f"alternate={int(alternate)} successor-charter={int(extend)} masks={len(masks)} codes={len(classes(masks))}")
    for a in BULK:
        for b in FINE:
            old,ok,change=actual(False,False,a,b)
            new,pass_,fresh=actual(False,True,a,b)
            assert ok and pass_ and not change and fresh
            assert old[:2]==new[:2]
    queries=0
    allmasks=set().union(*(allowed(a,c) for a,c in product((False,True),repeat=2)))
    for a,c in product((False,True),repeat=2):
        family=allowed(a,c)
        for code in range(len(classes(family))):
            for new in allmasks:
                data=bytes([code])
                assert verdict("hull",data,new,family)==verdict("direct",data,new,family)
                queries+=1
    print(f"{count} scope-qualified hull membership checks plus independent role graph reachability")
    print(f"{queries} three-valued checks on changed source-qualified masks against full supports")

if __name__=="__main__":check()
