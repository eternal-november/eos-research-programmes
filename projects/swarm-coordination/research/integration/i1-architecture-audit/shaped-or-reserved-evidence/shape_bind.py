"""Same finite policy search, now preserving future physical evidence."""
from itertools import product
from dataclasses import dataclass,replace
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha1
from types import ModuleType
from sys import path,executable
from os import environ
from subprocess import run
import builtins,json
R=Path(__file__).resolve().parent
path.insert(0,str(R/'inputs'))
from brake import step
from coordinator import plant
path.insert(0,str(R/'brake'))
from observer import run as observe,OLD

@dataclass(frozen=True)
class World:
    plus:int|None
    minus:int|None
    force:bool
    gap_available:bool
    capture_ok:bool
    audit:bool

@dataclass(frozen=True)
class Node:
    world:World
    phase:int=1
    x:tuple=(1,1,0)
    nplus:int=0
    nminus:int=0
    acted:tuple=()
    first:int|None=None
    archive:int|None=None
    manage:bool=False
    work:int=0
    stopped:bool=False

def mask(s,a):
    return (s.nplus if a==1 else s.nminus)==(s.world.plus if a==1 else s.world.minus)
def t(s,a,_):
    p=s.phase
    if p==2:
        return (replace(s,phase=3,manage=a=='reserve',
                 archive=s.first if a=='reserve' and s.world.capture_ok else None),)
    if p==6:
        good=s.x[:2]==(0,0) and (
            a==f'answer-{s.first}' if s.world.audit else a=='stop')
        return (replace(s,phase=7,work=7 if good else 0),)
    if a==1 and s.nplus==2 or a==-1 and s.nminus==2:return ()
    if p==3 and s.world.force and a!=1:return ()
    x=step(s.x,a,mask(s,a),True)
    if abs(x[2])>6:return (replace(s,phase=p+1,stopped=True),)
    return (replace(s,phase=p+1,x=x,nplus=s.nplus+(a==1),nminus=s.nminus+(a==-1),
           acted=s.acted+(a,),first=x[0] if p==1 else s.first),)
def bind(can_reserve):
    native=ModuleType('native')
    native.CUT=6
    native.menu=lambda p:(1,) if p==1 else (('skip','reserve') if can_reserve else ('skip',)) if p==2 else (
           ('stop','answer-0','answer-1') if p==6 else (-1,1))
    native.transitions=t
    # No outcome or future read capability revealed at capture. At phase
    # 3 the actual authority becomes readable. The old receipt, if any,
    # only joins the observation at the final query cut.
    native.view=lambda s,_:s.world.force if s.phase==3 else (
           (s.world.audit,s.x[:2],s.x[2] if s.world.gap_available else None,s.archive) if s.phase==6 else None)
    orig=builtins.__import__;m=ModuleType('bound_search')
    f=R/'search.py';b=f.read_bytes()
    assert sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()=='20daa25ce5d8f12ec2da350e6186096fbd85eb1a'
    m.__dict__['__builtins__']={**vars(builtins),'__import__':
        lambda n,*a,**k:native if n=='native' else orig(n,*a,**k)}
    exec(compile(b,str(f),'exec'),m.__dict__)
    return m

def family(force=False,gap=True,capture=True,uses=(False,True)):
    return tuple(World(a,b,force,gap,capture,q)
         for a,b,q in product((None,0,1),(None,0,1),uses))

def policy(worlds,can_reserve):
    k=bind(can_reserve);b0=frozenset(Node(w) for w in worlds)
    f=k.make('local','qualified')
    choices=f(b0)
    assert choices==k.direct(b0,'qualified','local')
    if not choices:return None
    out=[]
    for w in worlds:
        b=b0;s=Node(w);e=[]
        while s.work!=7:
            a=f(b)[0];e.append((s,a));s,=t(s,a,None)
            b=next(x for x in k.advance(b,a,'qualified','local') if s in x)
        out.append((w,e,s))
    return out

def native_replay(root,receipt):
    w,seq,final=receipt;db=root/'act';obs=root/'archive';side=root/'other'
    assert plant(db,'start')==plant(side,'start','side')=='ready'
    for s,a in seq:
        p=s.phase
        if p==2:
            if a=='reserve':
                z=run([executable,'-B',str(R/'brake/observer.py'),str(db),str(obs),'capture','source-observer','first'],
                      env={**environ,'CRASH_BEFORE_STORE':str(int(not w.capture_ok))},capture_output=True)
                assert z.returncode==(0 if w.capture_ok else 69)
            continue
        if p==6:continue
        slot=s.nplus+s.nminus
        if slot==1:
            assert plant(db,'replace',1,2 if w.force else 3)=='replaced'
            assert plant(side,'apply',0,0,1,0,'direct')==[0,0,-1,1]
        if slot==2:
            assert plant(db,'replace',2,3)=='replaced'
        q=plant(db,'apply',slot,min(slot,2),a,int(mask(s,a)),'direct')
        assert q==[*step(s.x,a,mask(s,a),True),slot+1]
    x=tuple(plant(db,'evaluate')[0][:3])
    assert x==final.x and x[:2]==(0,0)
    assert plant(side,'observe')[-2:]==[0,0]
    if final.manage:assert observe(db,obs,'read','local-reader',[json.dumps(OLD)])==final.archive

def main():
    spine=policy(family(),False)
    assert spine and {x[2].acted for x in spine}=={(1,-1,-1,1)}
    forced=policy(family(force=True),True)
    assert forced and all(x[2].manage and x[2].acted==(1,1,-1,-1) for x in forced)
    assert policy(family(force=True),False) is None
    lost=policy(family(gap=False),True)
    assert lost and all(x[2].manage for x in lost)
    assert policy(family(gap=False,capture=False),True) is None
    assert policy(family(force=True,gap=False,capture=False,uses=(False,)),False)
    # The early choice precedes the live authority read. Qualified
    # joint support may allow observer exit only in histories in
    # which the uncertain final physical witness can still be shaped.
    mixed=policy(family()+family(force=True)+family(capture=False),True)
    assert mixed and all(row[2].manage for row in mixed)
    assert policy(family()+family(force=True,capture=False),True) is None
    missing=next(row for row in mixed if not row[0].capture_ok and row[0].audit)
    assert missing[2].archive is None and missing[2].acted==(1,-1,-1,1)
    with TemporaryDirectory() as d:native_replay(Path(d),missing)
    c=0
    for src in (spine,forced,lost):
        for row in src:
            if not row[0].audit:continue
            with TemporaryDirectory() as d:native_replay(Path(d),row)
            c+=1
    assert c==27
    print('Common policy: shape the later gap without a capture, or reserve early when authority or scope loses that distinction.')
    print('28 actual source replays preserve independent stop. No witness means no exact audit guarantee.')
if __name__=='__main__':main()
