"""Proof-plane source closure; composing proposal and local effect is not one act."""
from dataclasses import dataclass,replace
from itertools import product
from types import SimpleNamespace
from episode import close,cells

@dataclass(frozen=True)
class World:
    old:str
    expiry:int
    shared:int
    lost:int
    cap:int
    due:int
    after:int

def outcome(w):
    paid=w.old!="pending-loss"
    hold=w.expiry if paid else 0
    q="n" if w.lost else {0:"n",2:"b",3:"a"}[hold]
    live=(w.old=="pending-ok")+int(w.shared and q!="n")
    # Declared group cut law: no new motion/authority before cut 2
    # besides this fixture's actual rebind and rolling-account source.
    return paid,hold,q,live

@dataclass(frozen=True)
class Node:
    w:World
    phase:int=1
    stopped:bool=False
    work:int=0
    result:tuple=()

class Source:
    CUT=2
    def menu(self,t):return {1:("observe-quote",),2:("propose-2",)}.get(t,())
    def transitions(self,s,a,m):
        if a not in self.menu(s.phase):return ()
        if s.phase==1:return (replace(s,phase=2),)
        w=s.w;paid,hold,q,live=outcome(w)
        admitted=hold>=3 and w.due>=3 and live+4<=w.cap
        post=2+(not w.after) if admitted else 0
        return (replace(s,phase=3,work=7,
                result=(paid,2*admitted,post,True,4*admitted)),)
    def view(self,s,m):
        w=s.w;_,_,q,live=outcome(w)
        if s.phase==2:return (q,live,w.cap,w.due,1)
        return s.result

def build():
    k=Source()
    root=frozenset(Node(World(*w)) for w in product(
        ("history","pending-ok","pending-loss"),(2,3),(0,1),(0,1),(4,5),(2,3),(0,1)))
    parts={}
    for b in cells(k,root,"observe-quote").values():
        g={b:SimpleNamespace(action="propose-2")}
        for v in cells(k,b,"propose-2").values():
            assert all(x.work==7 and not x.stopped for x in v)
            g[v]=SimpleNamespace(action="done")
        parts[b]=g
    def verify(k,b,g):
        assert g[b].action=="propose-2"
        reached=cells(k,b,g[b].action)
        assert set(g)=={b,*reached.values()}
        for c in reached.values():assert g[c].action=="done" and all(t.work==7 for t in c)
    im=close(k,root,{root:"observe-quote"},2,parts,verify,"yard:actuation-local-hold-v1")
    assert len(root)==192
    return im

