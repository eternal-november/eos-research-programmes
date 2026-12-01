"""Proof model for a portable resolution of a posted exact custody."""
from dataclasses import dataclass, replace
from itertools import product
from native_delayed_binding import SUPPORTS, cutoff,SHUT_AT,MAX_C,MAX_E
from frozen_family import ep

MODES=("first","portable","saturated","no_scope","old_active","superseded","lost_copy")
ALL=tuple((j,e,d,bind,mode) for j,pairs in enumerate(SUPPORTS)
          for e,d in pairs for bind,mode in product((False,True),MODES))
SEALED=frozenset({"first","portable","saturated","superseded","lost_copy"})
ARCHIVED=frozenset({"portable","superseded"})

@dataclass(frozen=True)
class Node:
    world:tuple
    phase:int=0
    tick:int=3
    heard:str=""
    grade:str=""
    stopped:bool=False
    @property
    def work(self):
        return 7 if self.grade else 0

def after_seal(w):
    _,e,d,will,mode=w
    prior=will and 3+e+d<4
    return ("K" if prior else "N") if mode in SEALED else None

class Source:
    CUT=5
    def menu(self,k):
        return ("seal4","query6","query8","egress-old","settle-new","defer")
    def view(self,s,mode):
        return (s.tick,s.heard,s.grade)
    def transitions(self,s,a,mode):
        j,e,d,will,m=s.world
        seal=after_seal(s.world)
        committed=seal=="K" or seal is None and will and 3+e+d<s.tick
        if a in ("seal4","query6","query8"):
            t=int(a[-1])
            if (s.tick,t) not in ((3,4),(4,6),(6,8)) or s.heard in ("K","N"):return ()
            if t==4: heard=seal if m=="first" else "U" if m=="old_active" else "-"
            elif m=="portable":heard=seal
            elif m=="superseded":heard="S"
            elif m=="old_active":
                heard="K" if will and 3+e+d<t else "N" if t>=cutoff(SHUT_AT,SUPPORTS[j]) else "U"
            else:heard="-"
            return (replace(s,phase=s.phase+1,tick=t,heard=heard),)
        if a=="egress-old" and s.heard=="K" and committed:
            return (replace(s,phase=s.phase+1,tick=s.tick+3,grade="old"),)
        if a=="settle-new" and s.heard=="N" and not committed and s.tick+4<=MAX_C and s.tick+10<=MAX_E:
            return (replace(s,phase=s.phase+1,tick=s.tick+10,grade="replacement"),)
        if a=="defer" and s.tick==8 and s.heard!="K":
            return (replace(s,phase=s.phase+1,grade="pending"),)
        return ()

def pick(s):
    if s.grade:return "done"
    if s.tick==3:return "seal4"
    if s.heard=="K":return "egress-old"
    if s.heard=="N" and s.tick<=6:return "settle-new"
    return "query6" if s.tick==4 else "query8" if s.tick==6 else "defer"

def compile_plan():
    k=Source();root=frozenset(Node(w) for w in ALL)
    def make(B):
        table={}
        def step(Q):
            if Q in table:return
            a,={pick(s) for s in Q}
            table[Q]=ep.Step(-1,a,())
            if a!="done":
                for R in ep.cells(k,Q,a).values():step(R)
        step(B);return table
    def validate(k,B,t):
        assert t==make(B)
    tails={p:make(p) for p in ep.cells(k,root,"seal4").values()}
    img=ep.close(k,root,{root:"seal4"},1,tails,validate,"cave-portable-seal:v1")
    x=next(B for B in tails if all(s.heard=="-" for s in B))
    try:ep.cells(k,x,"settle-new")
    except ep.Reject as e:assert str(e)=="action not total"
    else:raise AssertionError("live unknown effect admitted")
    return img
