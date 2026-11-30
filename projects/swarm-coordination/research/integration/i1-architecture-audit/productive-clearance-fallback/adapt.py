"""A productive detour and a paid observation are primitive choices."""
from pathlib import Path
from hashlib import sha1
from types import ModuleType
from dataclasses import dataclass,replace
from itertools import product
from functools import lru_cache
import builtins
from proof import states,step,pos,T,N
from activation_check import transport
R=Path(__file__).resolve().parent

@dataclass(frozen=True)
class World:
    kind:str
    due:int
    contact:bool=True
    qualified:bool=True
@dataclass(frozen=True)
class Node:
    phase:int
    world:World
    pose:tuple=(2,1,'RIGHT')
    evidence:str='-'
    debit:int=0
    side:bool=False
    work:int=0
    stopped:bool=False

@lru_cache(None)
def sample(cap,kind,probe,contact,qualified):
    w,_,clear,_,_=states(kind)
    payload=str(int(clear)) if probe else '-'
    side,got,rx,tx=transport(cap,contact,False,True,(payload,'-','-'))
    return side,got if qualified else '-',tx

@lru_cache(None)
def physical(kind,pose,act):
    w=states(kind)[0]
    robot=w.agents[0]
    robot.x,robot.y,robot.dir=pose[0],pose[1],N.Direction[pose[2]]
    w._recalc_grid()
    step(w,a=T[act])
    moved=pos(robot)!=pose[:2]
    return (*pos(robot),robot.dir.name), act=='FORWARD' and not moved

def engine(cap):
    provider=ModuleType('native')
    provider.CUT=5
    provider.menu=lambda t:('skip','probe') if t==1 else ('FORWARD','LEFT','RIGHT')
    provider.view=lambda s,_:(s.pose,s.evidence) # no hidden occupancy, deadline, or contact
    def advance(s,a,_):
        if s.phase==1:
            side,receipt,fee=sample(cap,s.world.kind,a=='probe',s.world.contact,s.world.qualified)
            assert side
            return (replace(s,phase=2,side=side,evidence=receipt,debit=fee),)
        if s.work==7 or s.stopped:return ()
        if s.phase-1>s.world.due:
            return (replace(s,phase=s.phase+1,stopped=True),)
        new,blocked=physical(s.world.kind,s.pose,a)
        # A native denial is not a lawful way to probe the cell; the
        # source did not hit the shaped duty even though it prevented contact.
        return (replace(s,phase=s.phase+1,pose=new,stopped=blocked,
                   work=7 if new[:2]==(3,0) and s.side and not blocked else 0),)
    provider.transitions=advance
    orig=builtins.__import__
    file=R/'search.py'
    b=file.read_bytes()
    assert sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()=='20daa25ce5d8f12ec2da350e6186096fbd85eb1a'
    m=ModuleType('bound_search')
    m.__dict__['__builtins__']={**vars(builtins),'__import__':
      lambda n,*a,**k:provider if n=='native' else orig(n,*a,**k)}
    exec(compile(b,str(file),'exec'),m.__dict__)
    return m,provider

def check(cap,worlds):
    m,p=engine(cap); initial=frozenset(Node(1,w) for w in worlds)
    win=m.make('local','declared')
    roots=win(initial)
    assert roots==m.direct(initial,'declared','local')
    if not roots:return None
    result=[]
    for world in worlds:
        node=Node(1,world); belief=initial
        outs=[]
        while node.work!=7:
            a=win(belief)[0]
            node,=p.transitions(node,a,'declared')
            cells=m.advance(belief,a,'declared','local')
            belief=next(b for b in cells if node in b)
            outs.append(a)
            assert not node.stopped
        assert node.pose[:2]==(3,0) and node.side
        result.append((world.kind,node.debit,len(outs)-1,tuple(outs)))
    return result

def main():
    variants=('near','reoccupied','far')
    relaxed=[World(k,4) for k in variants]
    fast=[World(k,3 if k=='far' else 4) for k in variants]
    routine=check(4,relaxed)
    assert [(k,bytes_,steps) for k,bytes_,steps,_ in routine]==[(k,0,4) for k in variants]
    assert check(4,fast) is None
    best=check(5,fast)
    assert [(k,bytes_,steps) for k,bytes_,steps,_ in best]==[
        ('near',1,4),('reoccupied',1,4),('far',1,3)]
    # Direction cannot be rescued if loss or a stale/unqualified
    # observation is admitted in the compressed fast family.
    # When only the physically clear world can lose the response,
    # silence is an informative cell. Admitting the same loss on both
    # worlds breaks that inference without changing any successful read.
    assert check(5,fast+[World('far',3,False)]) is not None
    assert check(5,fast+[World('far',3,False),World('near',4,False)]) is None
    assert check(5,fast+[World('far',3,True,False),World('near',4,True,False)]) is None
    assert check(4,relaxed+[World('far',4,False),World('near',4,False)]) is not None
    assert check(4,[World('far',3)])[0][2]==3
    print('Frozen selector: 4-move detour without a read; scoped fast service needs the one-byte witness.')
    print('Contact loss keeps the slower service viable, not the fast guarantee.')
if __name__=='__main__':main()
