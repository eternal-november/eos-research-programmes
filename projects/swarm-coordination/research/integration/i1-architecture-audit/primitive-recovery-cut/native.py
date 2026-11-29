"""Actual selected RWARE primitive moves used on both model and replay sides."""
from pathlib import Path
import isolated
import motion_journal as j
from dataclasses import dataclass, replace
iso=isolated
n=iso.load_native(Path(__file__).resolve().with_name('native_source.py'))
A=n.Action
CUT=5
# index: S, west supplier, east supplier, north/south blockers, D
S=0; W=1; E=2; N=3; B=4; D=5
GATE=(2,2)
class Plant(j.Plant):
    def initial(self):
        w=super().start()
        n.Agent.counter=0
        r,l,u=n.Direction.RIGHT,n.Direction.LEFT,n.Direction.UP
        w.agents=[n.Agent(*p,d,0) for p,d in (
            ((1,2),r),((0,2),r),((4,2),l),((3,1),l),((3,3),l),((3,4),r))]
        w.n_agents=6
        w._recalc_grid()
        return w
    def restore(self,s):
        w=self.initial()
        w._cur_steps=s[0]
        for a,(x,y,d) in zip(w.agents,s[1]):
            a.x,a.y,a.dir=x,y,n.Direction(d)
        w._recalc_grid()
        return w
    def pulse(self,s,changes):
        w=self.restore(s)
        cmd=[A.NOOP.value]*6
        for i,a in changes:cmd[i]=a.value
        n.step(w,cmd)
        return snap(w)
plant=Plant(iso,n)
def snap(w):return w._cur_steps,tuple((a.x,a.y,a.dir.value) for a in w.agents)
def pos(s,i):return s[1][i][:2]

@dataclass(frozen=True)
class State:
    phase:int
    image:tuple
    blocked:str=''
    owner:int=0
    work:int=0 # S =1, inherited exact O =2, separate D =4
    stopped:bool=False
    grant:int=0

def initial():return State(1,snap(plant.initial()),owner=0,grant=0)
def first_rebind(s):
    assert s.grant==0 and s.phase==1
    return replace(s,grant=1)

def physical(st,move,version):
    """Mutation at a controlled effect cut. Requires the actual current grant."""
    t=st.phase
    if st.stopped or t>CUT:return None
    if move=='wait': actions=[]
    elif t==1 and move=='enter' and version==st.grant==1:actions=[(S,A.FORWARD)]
    elif t==2 and move in ('left','right'):
        actions=[(S,A.LEFT if move=='left' else A.RIGHT)]
    elif t==3 and move=='exit':actions=[(S,A.FORWARD)]
    elif t in (4,5) and move in ('west','east'):
        who=W if move=='west' else E
        if (version,who)!=(st.grant,st.owner):return None
        actions=[(who,A.FORWARD)]
    else:return None
    # At a common logical cut the disjoint independent actuator is
    # scheduled by its own duty and always has a separate path.
    if t==2:actions.append((D,A.FORWARD))
    image=plant.pulse(st.image,actions)
    work=st.work
    if t==2 and pos(image,D)==(4,4):work|=4
    if t==3 and pos(image,S) in ((2,1),(2,3)):work|=1
    if t in (4,5) and st.owner and pos(image,st.owner)==GATE:work|=2
    # Eligibility includes authorized actor and actual path reservation,
    # not merely native collision prevention.
    if t in (4,5) and move in ('west','east') and not work&1:return None
    return replace(st,phase=t+1,image=image,work=work)

def fault(st,blocked):
    # Fires after an actual entry while duties S and O remain open.
    assert st.phase==2 and pos(st.image,S)==GATE and st.work==0
    mover=N if blocked=='north' else B
    image=plant.pulse(st.image,[(mover,A.FORWARD)])
    assert pos(image,mover)==((2,1) if blocked=='north' else (2,3))
    return replace(st,image=image,blocked=blocked,owner=W if blocked=='north' else E,grant=2)

def view(st,mode):
    # Independent occupancy supplier projects actual exit blockage to a
    # qualified indication. Its time of availability is a family input.
    cue=''
    if st.blocked and st.phase >= (2 if mode=='timely' else 3):
        # Read native recorded positions, not the hidden setup key.
        ns=pos(st.image,N)==(2,1);ss=pos(st.image,B)==(2,3)
        assert ns!=ss
        cue='north' if ns else 'south'
    active=st.owner if st.phase>=4 else 0
    return (st.phase,pos(st.image,S),st.image[1][S][2],cue,active,st.work,st.stopped)

def transitions(st,move,grade):
    if st.phase==1 and move=='wait':return (replace(st,phase=2,stopped=True),)
    advanced=physical(st,move,st.grant)
    if advanced is None:return ()
    if st.phase==1 and move=='enter':
        return tuple(fault(advanced,q) for q in ('north','south'))
    if grade=='early-stop' and st.phase==3:
        return (advanced,replace(advanced,stopped=True))
    return (advanced,)

def menu(phase):
    return {1:('enter','wait'),2:('left','right','wait'),3:('exit','wait'),
            4:('west','east','wait'),5:('west','east','wait')}[phase]
