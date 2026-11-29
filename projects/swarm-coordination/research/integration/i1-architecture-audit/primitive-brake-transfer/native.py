"""Adapter to the pinned exclusive-slot brake transition, no supplied policy suffix."""
from dataclasses import dataclass,replace
from brake import step
CUT=4
CAP=8
@dataclass(frozen=True)
class State:
    phase:int
    speeds:tuple
    grip:int # which of the two authorities survives at the late cut
    lost:bool # first brake erased by actuator interaction
    side:bool=False
    stopped:bool=False
    @property
    def work(self):
        return int(self.speeds[0]==0)+2*int(self.speeds[1]==0)+4*int(self.side)
def available(t,grip):
    return 2 if t==1 else grip if t==2 else 3
def menu(t):
    return (1,-1,0)
def transitions(s,a,grade):
    mask=available(s.phase,s.grip)
    if a==1 and not mask&2 or a==-1 and not mask&1:
        return ()
    x=step(s.speeds,a,s.phase==1 and s.lost,True)
    if x is None or abs(x[2])>CAP:return ()
    return (replace(s,phase=s.phase+1,speeds=x,side=s.side or s.phase==2),)
def view(s,mode):
    granted=available(s.phase,s.grip) if s.phase!=2 or mode=='timely' else None
    return (s.phase,s.speeds[:2],granted,s.side)
def start(lost=False):
    return frozenset(State(1,(2,2,0),m,lost) for m in (1,2))
