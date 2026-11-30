"""A repair leaves (or loses) access to evidence about the next actual fault."""
from pathlib import Path
from hashlib import sha1
from types import ModuleType
from dataclasses import dataclass,replace
from functools import lru_cache
from itertools import product
import builtins
from proof import plant,pos,T,N
from activation_check import transport

R=Path(__file__).resolve().parent
INIT=((2,2,'RIGHT'),(3,2,'DOWN'),(1,0,'DOWN'),(3,0,'DOWN'),(1,4,'UP'),(3,4,'UP'))
def pose(w):return tuple((*pos(a),a.dir.name) for a in w.agents)

@lru_cache(None)
def native(q,actor,action):
    w=plant();N.Agent.counter=0
    w.shelfs=[];w.goals=[];w.request_queue=[]
    w.agents=[N.Agent(x,y,N.Direction[d],0) for x,y,d in q]
    w.n_agents=len(q);w._recalc_grid()
    commands=[T.NOOP.value]*len(q);commands[actor]=T[action].value
    N.step(w,commands)
    return pose(w)

@lru_cache(None)
def realized_fault(q,fault):
    assert q[0][:2] in ((2,1),(2,3))
    y=q[0][1]
    if fault=='none':return q
    i={('left',1):2,('right',1):3,('left',3):4,('right',3):5}[fault,y]
    z=native(q,i,'FORWARD')
    expect=(1 if fault=='left' else 3,y)
    assert z[i][:2]==expect and q[i][:2]!=expect and z[0]==q[0]
    return z

def authorized(q):
    y=q[0][1]
    # The original right inspection face is used if still clear.
    # Closure of that particular face authorizes its paired left face.
    return 1 if any(p[:2]==(3,y) for p in q[1:]) else 3

@lru_cache(None)
def readout(cap,q,link):
    # RF supplier fixture: only the north staging row provides contact.
    # Old report has a separate origin and is charged at the same receiver.
    value=authorized(q)
    side,got,rx,tx=transport(cap,link and q[0][1]==1,False,True,(str(int(value==3)),'-','-'))
    assert side and rx<=cap and tx==1
    return got,side

@dataclass(frozen=True)
class World:
    fault:str
    link:bool=True
@dataclass(frozen=True)
class State:
    phase:int
    world:World
    q:tuple=INIT
    row:int=0
    target:int=0
    seen:str='-'
    side:bool=False
    inspected:bool=False
    stopped:bool=False
    work:int=0

def bind(cap,local=False):
    interface=ModuleType('native')
    interface.CUT=5 if local else 4
    interface.menu=lambda t:(('LEFT','RIGHT') if t==1 else
        ('FORWARD',) if t==2 else ('LEFT','RIGHT','FORWARD','inspect') if local else ('LEFT','RIGHT','FORWARD'))
    # New authority/occupied poses are evaluator-truth only until exposed.
    interface.view=lambda s,_:(s.q[0],s.seen)
    def advance(s,a,_):
        if s.phase==2:
            p=native(s.q,0,a)
            assert p[0][:2] in ((2,1),(2,3))
            new=realized_fault(p,s.world.fault)
            at=authorized(new);seen,side=readout(cap,new,s.world.link)
            return (replace(s,phase=3,q=new,row=new[0][1],target=at,seen=seen,side=side),)
        if a=='inspect':
            if s.inspected or s.phase!=3:return ()
            report = str(int(s.target==3))
            # A local read costs one actual cut/WAIT. This is a qualified
            # source-owned read in the expanded scoped fixture.
            q=native(s.q,0,'NOOP')
            return (replace(s,phase=4,q=q,seen=report,inspected=True),)
        q=native(s.q,0,a)
        if a=='FORWARD' and q[0][:2]==s.q[0][:2]:
            return (replace(s,phase=s.phase+1,stopped=True),)
        arrived=q[0][:2]==(s.target,s.row) and s.target!=0
        return (replace(s,phase=s.phase+1,q=q,work=7 if arrived and s.side else 0),)
    interface.transitions=advance
    orig=builtins.__import__
    p=R/'search.py';s=p.read_bytes()
    assert sha1(f'blob {len(s)}\0'.encode()+s).hexdigest()=='20daa25ce5d8f12ec2da350e6186096fbd85eb1a'
    m=ModuleType('bound_search')
    m.__dict__['__builtins__']={**vars(builtins),'__import__':
        lambda n,*a,**k:interface if n=='native' else orig(n,*a,**k)}
    exec(compile(s,str(p),'exec'),m.__dict__)
    return m,interface

def solve(cap,worlds,local=False,forced=None):
    m,backend=bind(cap,local)
    belief=frozenset(State(1,w) for w in worlds)
    good=m.make('local','qualified')
    roots=good(belief)
    assert roots==m.direct(belief,'qualified','local')
    if forced is not None:roots=tuple(a for a in roots if a==forced)
    if not roots:return None
    outcomes=[]
    for w in worlds:
        s=State(1,w);b=belief;actions=[]
        while s.work!=7:
            a=roots[0] if not actions else good(b)[0]
            actions.append(a)
            s,=backend.transitions(s,a,'qualified')
            b=next(x for x in m.advance(b,a,'qualified','local') if s in x)
            assert not s.stopped
        outcomes.append((w,tuple(actions),s.q[0][:2]))
        assert s.side
    return outcomes

def main():
    worlds=tuple(World(x) for x in ('none','left','right'))
    # Old physical path is blocked by a stationary actual source actor.
    assert native(INIT,0,'FORWARD')[0]==INIT[0]
    good=solve(5,worlds)
    assert [r[1] for r in good]==[
        ('LEFT','FORWARD','RIGHT','FORWARD'),
        ('LEFT','FORWARD','RIGHT','FORWARD'),
        ('LEFT','FORWARD','LEFT','FORWARD')]
    assert [r[2] for r in good]==[(3,1),(3,1),(1,1)]
    assert solve(5,worlds,forced='RIGHT') is None
    assert solve(4,worlds) is None
    wide=worlds+(World('left',False),World('right',False))
    assert solve(5,wide) is None
    fallback=solve(4,wide,local=True,forced='RIGHT')
    assert all('inspect' in r[1] and len(r[1])==5 for r in fallback)
    assert [r[2] for r in fallback]==[(3,3),(3,3),(1,3),(3,3),(1,3)]
    print('The frozen policy chooses north to preserve access to the second-fault evidence.')
    print('At the tight deadline south or a lost qualified link cannot guarantee settlement.')
    print('One extra cut permits a productive local inspection and the right physical continuation.')
if __name__=='__main__':main()
