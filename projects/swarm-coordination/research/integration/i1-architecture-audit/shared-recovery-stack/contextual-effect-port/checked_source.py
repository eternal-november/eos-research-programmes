"""Qualify the existing physical port from its actual pinned primitive source.

The verification is exhaustive over the declared finite input carrier
and uses source-owned SQLite apply/observe/lease, not a list of successes.
The declared scope schedule and all physical states outside this finite
model still need their own source interpretation.
"""
from collections import deque
from dataclasses import dataclass,replace
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
from hashlib import sha256
from functools import lru_cache
from types import MappingProxyType
from contextlib import closing

from native import CUT,CAP,State,available,menu,start,transitions,view
from plant import connect,apply,get,op
from brake import step
from source_qualification import qualify,QualificationError

INTERFACE='registered-source-law'
SOURCE='primitive-brake-transfer-964'
PINNED_SHA256=(
 ('plant.py','aaebbe2dbe52c74a574286dc45adda15c41b250b14d56360ed1fa5d0ee990fc1'),
 ('brake.py','be7706961a53fa24fc599e1c724afc9319d06439620f76a2c3fe82b840dd788f'),
 ('native.py','24550ea3036530beb7ae02f6c39d20fc9fec900cc6b29a63c80c0769b605cadd'),
 ('catalogue.py','a04df442716200c85a27363085413cf2e6e7860ce1bb2fafea5c3f6bea434ae6'))


@dataclass(frozen=True)
class Primitive:
    kind: str
    actual: tuple|None
    read: tuple
    charged: bool
    controlled_offer: bool

TESTS={k:(lambda t,k=k:getattr(t,k),lambda t,k=k:getattr(t,k))
       for k in ('kind','actual','read','charged','controlled_offer')}

@dataclass(frozen=True)
class Artifact:
    source_id: tuple
    interface: str
    model_id: tuple
    complete_states: frozenset
    reflection: object
    raw_count: int
    def observe(self,state,schema):
        return view(state,schema)
    def successor(self,state,action):
        return transitions(state,action,'declared')
    def accepts(self,source,schema,grade,deadline):
        return (source==SOURCE and schema in ('timely','late')
                and grade=='declared' and 1<=deadline<=CUT)

def signature():
    p=Path(__file__).resolve().parents[1]/'pinned'
    return tuple((f,sha256((p/f).read_bytes()).hexdigest())
                 for f in ('plant.py','brake.py','native.py','catalogue.py'))

def state_after(s,x):
    return replace(s,phase=s.phase+1,speeds=tuple(x),side=s.side or s.phase==2)

def relation_cell(db,path,s,a,stale):
    # Populate an arbitrary state reached from the authoritative raw closure
    # below; test exact physical source code and its consuming transaction.
    mask=available(s.phase,s.grip)
    slot=s.phase-1
    epoch=3
    db.execute('delete from effects')
    db.execute('update plant set p=?,f=?,g=?,slot=?,gen=?,scope=?',
               (*s.speeds,slot,epoch,mask))
    before=get(db)
    reply=apply(db,slot,epoch-int(stale),a,s.phase==1 and s.lost,'direct')
    after=get(db)
    ledger=tuple(db.execute('select * from effects'))
    t,k,p,f=op(path,'observe',[])
    assert op(path,'lease',[])==list(after[3:])
    assert k==after[4]
    observed=(t,p,f)
    if reply==['denied']:
        assert after==before and not ledger
        return Primitive('denied',None,observed,False,False),None
    x=tuple(after[:3])
    assert reply==[*x,slot+1] and after[3:]==(slot+1,epoch,mask)
    assert ledger==((slot,epoch,a,int(s.phase==1 and s.lost)),)
    kind='applied' if abs(x[2])<=CAP else 'exceeded-gap'
    return Primitive(kind,x,observed,True,kind=='applied'),state_after(s,x)

def projected_cell(s,a,stale):
    mask=available(s.phase,s.grip)
    denied=stale or (a==1 and not mask&2) or (a==-1 and not mask&1)
    options=() if stale else transitions(s,a,'declared')
    if denied:
        assert not options
        return Primitive('denied',None,(s.phase-1,*s.speeds[:2]),False,False)
    y=step(s.speeds,a,s.phase==1 and s.lost,True)
    assert y is not None
    if abs(y[2])>CAP:
        assert not options
        return Primitive('exceeded-gap',y,(s.phase,*y[:2]),True,False)
    assert len(options)==1 and options[0]==state_after(s,y)
    return Primitive('applied',y,(s.phase,*y[:2]),True,True)

def tables():
    raw,exported={},{}
    seeds=set().union(start(False),start(True))
    visited=set(seeds)
    todo=deque(sorted(seeds,key=repr))
    with TemporaryDirectory() as root,closing(connect(Path(root)/'source')) as db:
        db.executescript("""create table plant(p,f,g,slot,gen,scope);
                           insert into plant values(0,0,0,0,0,0);
                           create table effects(slot primary key,gen,a,erased);""")
        path=str(Path(root)/'source')
        while todo:
            s=todo.popleft()
            if s.phase>CUT:continue
            for a,stale in product(menu(s.phase),(False,True)):
                k=(s,a,stale)
                raw[k],n=relation_cell(db,path,s,a,stale)
                exported[k]=projected_cell(s,a,stale)
                if n is not None and n not in visited:
                    visited.add(n);todo.append(n)
    return frozenset(visited),raw,exported

@lru_cache(None)
def certified_default():
    states,raw,exported=tables()
    model=signature()
    if model!=PINNED_SHA256:
        raise QualificationError('unregistered primitive artifacts')
    identity={k:k for k in raw}
    proof=qualify(model,SOURCE,raw,exported,identity,TESTS)
    return Artifact(model,INTERFACE,model,frozenset(s for s in states if abs(s.speeds[2])<=CAP),proof,len(raw))
