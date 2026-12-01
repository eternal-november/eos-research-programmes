"""Common closed policy; actual source outputs, no hidden operator state."""
from dataclasses import dataclass,replace
from itertools import product
from ep import episode

MODES=("serial","occupied","missed-state","missed-grant","revoked","wrong")

@dataclass(frozen=True)
class State:
    w:tuple
    phase:int=0
    heard:tuple=()
    stopped:bool=False
    @property
    def work(self):return 7 if self.phase==3 else 0

class Law:
    CUT=3
    def view(self,s,mode):return s.heard
    def menu(self,t):return ("read-local","replay-receipt","apply-live","hold","tell-route","hold-route")
    def transitions(self,s,a,mode):
        prior,m,lose=s.w
        if a=="read-local" and s.phase==0:
            tag="old" if prior else "live"
            if m in ("missed-state","wrong"):tag="unknown"
            grant=m not in ("missed-grant","occupied")
            return (replace(s,phase=1,heard=(tag,grant)),)
        if s.phase==1:
            tag,grant=s.heard
            if a=="hold":
                if tag=="old" or tag=="live" and grant:return ()
                value="pending"
            elif a=="replay-receipt" and tag=="old":
                value="settled"
            elif a=="apply-live" and tag=="live" and grant:
                value="pending" if m=="revoked" else "settled"
            else:return ()
            return (replace(s,phase=2,heard=(value,)),)
        if s.phase==2 and ((a=="tell-route")== (s.heard==("settled",))) and a in ("tell-route","hold-route"):
            qualified=a=="tell-route" and not lose
            return (replace(s,phase=3,heard=("done",qualified)),)
        return ()

def pick(s):
    if s.phase==0:return "read-local"
    if s.phase==1:
        t,g=s.heard
        return "replay-receipt" if t=="old" else "apply-live" if t=="live" and g else "hold"
    if s.phase==2:return "tell-route" if s.heard==("settled",) else "hold-route"
    return "done"

def compile_image():
    k=Law();root=frozenset(State(w) for w in product((False,True),MODES,(False,True)))
    def make(Q):
        table={}
        def walk(B):
            if B in table:return
            a,={pick(s) for s in B}
            table[B]=episode.Step(-1,a,())
            if a!="done":
                for C in episode.cells(k,B,a).values():walk(C)
        walk(Q);return table
    front=episode.cells(k,root,"read-local")
    for B in front.values():
        if next(iter(B)).heard[0]=="live":
            try:episode.cells(k,B,"replay-receipt")
            except episode.Reject as e:assert str(e)=="action not total"
            else:raise AssertionError("handoff accepted as a completed receipt")
    def qualify(k,B,tab):assert tab==make(B)
    return episode.close(k,root,{root:"read-local"},1,{B:make(B) for B in front.values()},
                         qualify,"resource:exact-live-duty-v1")
