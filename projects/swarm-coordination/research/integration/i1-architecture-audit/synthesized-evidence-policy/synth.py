"""Bind the frozen generic strong planner to evidence actions and costs."""
import builtins
from dataclasses import dataclass
from types import ModuleType
from pathlib import Path
from hashlib import sha1
@dataclass(frozen=True)
class State:
    phase:int
    world:object
    query:bool
    reserve:bool=False
    observed:object=None
    spent:int=0
    work:int=0
    stopped:bool=False

def bind(provider,cap):
    path=Path(__file__).with_name('search.py')
    raw=path.read_bytes()
    assert sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest()=='20daa25ce5d8f12ec2da350e6186096fbd85eb1a'
    native=ModuleType('native')
    native.CUT=2
    native.menu=lambda cut: ('skip','reserve') if cut==1 else ('use-present','read-late')
    native.transitions=lambda state,action,_:provider.advance(state,action,cap)
    def view(state,_):
        if state.phase==2:return state.query,state.observed
        return state.observed
    native.view=view
    orig=builtins.__import__
    env=ModuleType('bound_search')
    env.__dict__['__builtins__']={**vars(builtins),'__import__':
        lambda name,*a,**k:native if name=='native' else orig(name,*a,**k)}
    exec(compile(raw,str(path),'exec'),env.__dict__)
    return env

def initial(worlds,uses,relation=None):
    pairs=frozenset((w,q) for w in worlds for q in uses)
    admitted=pairs if relation is None else frozenset(relation)
    if not admitted or not admitted<=pairs:
        raise ValueError('empty or outside declared support')
    return frozenset(State(1,w,q) for w,q in admitted)

def extend(installed,additions):
    # The relation is independently qualified. There is no implicit
    # product, scope revision, or deletion of old commitments.
    return frozenset(installed)|frozenset(additions)

def solve(provider,worlds,uses,limits,installed=None,relation=None):
    belief=initial(worlds,uses,relation)
    for cap in limits:
        e=bind(provider,cap)
        win=e.make('visible','qualified')
        assert win(belief)==e.direct(belief,'qualified','visible')
        roots=win(belief)
        if installed is not None:roots=tuple(a for a in roots if a==installed)
        if roots:
            root=roots[0]
            cells=e.advance(belief,root,'qualified','visible')
            return (cap,root,{(next(iter(c)).query,next(iter(c)).observed):win(c)[0] for c in cells})
    return None

def replay_policy(provider,worlds,uses,result,relation=None):
    budget,root,choices=result
    counter=0
    for before in initial(worlds,uses,relation):
        s=provider.advance(before,root,budget)[0]
        action=choices[s.query,s.observed]
        t=provider.advance(s,action,budget)[0]
        assert t.work==7 and t.spent<=budget
        counter+=1
    return counter
