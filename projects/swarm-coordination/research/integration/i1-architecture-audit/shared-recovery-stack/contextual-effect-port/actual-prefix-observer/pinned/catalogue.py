"""Exact bounded certificate join on qualified observation histories.

A row enumerates extendable partial bindings for *one* possible initial
state. The binding key is a prefix visible to the controller, not the
initial state. State identities index the evidence table, never the policy.
"""
from dataclasses import dataclass
from functools import lru_cache
from native import CUT,menu,transitions,view

DONE = 'done'

@dataclass(frozen=True)
class Context:
    source: str
    schema: str
    grade: str
    deadline: int

def merge(left, right):
    """Union of reachable bindings. None is a real disagreement."""
    out = dict(left)
    for k,a in right:
        if k in out and out[k]!=a:
            return None
        out[k]=a
    return frozenset(out.items())

def join(left, right):
    out = set()
    for a in left:
        for b in right:
            candidate = merge(a,b)
            if candidate is not None:
                out.add(candidate)
    return frozenset(out)

def rekey(bindings, project):
    """Transport one checked policy through pure observation coarsening.

    This does not prove the projection describes the target source law.
    A row cannot be transported if two reachable responses disagree.
    """
    out={}
    for trace, act in bindings:
        key=tuple((a,project(o)) for a,o in trace)
        if key in out and out[key]!=act:
            return None
        out[key]=act
    return frozenset(out.items())

class Catalogue:
    """This instance is for one already-qualified native source context."""
    def __init__(self, context):
        self.ctx=context
        self.row = lru_cache(None)(self._row)

    def _row(self, s, prefix):
        # A terminal world can still have a lawful continuation; a hidden
        # terminal flag does not authorize stopping in a mixed belief.
        out={frozenset({(prefix,DONE)})} if s.work==7 else set()
        if s.phase>self.ctx.deadline or s.stopped:
            return frozenset(out)
        for act in menu(s.phase):
            nexts=transitions(s,act,self.ctx.grade)
            if not nexts: # illegal or stuck is not an unvisited binding
                continue
            choices = frozenset({frozenset({(prefix,act)})})
            for z in nexts:
                next_prefix=prefix+((act,view(z,self.ctx.schema)),)
                choices=join(choices,self.row(z,next_prefix))
                if not choices:
                    break
            out.update(choices)
        return frozenset(out)

    def joined(self, belief):
        if not belief:
            return frozenset()
        t=next(iter(belief)).phase
        assert all(s.phase==t for s in belief)
        options=frozenset({frozenset()})
        for s in belief:
            options=join(options,self.row(s,()))
            if not options:
                break
        return options

    def first(self, belief):
        if not belief:
            return ()
        if all(s.work==7 for s in belief):
            return (DONE,)
        t=next(iter(belief)).phase
        roots={dict(p)[()] for p in self.joined(belief)}
        return tuple(a for a in menu(t) if a in roots)

def make(mode,grade,limit=CUT):
    assert mode in ('late','timely') and grade=='declared'
    return Catalogue(Context('primitive-brake-transfer-964',mode,grade,limit)).first
