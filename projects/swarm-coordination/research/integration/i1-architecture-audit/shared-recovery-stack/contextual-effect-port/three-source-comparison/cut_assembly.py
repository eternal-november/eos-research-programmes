"""Bounded common-cut comparison for independently owned qualified source rows."""
from dataclasses import dataclass
from enum import Enum

class Owner(Enum):
    ACTUATOR='actuator db'
    RADIO='pinned broker callback'
    ROUTE='scope registry db'

@dataclass(frozen=True)
class Block:
    owner: Owner
    cut: int
    session: object
    payload: object

class Unassembled(ValueError):pass

class Scope:
    """The fixture driver exports existing qualified observations on one clock."""
    def __init__(self):
        self.context=object()
        self.cut=0
        self.known={}
    def new_cut(self):
        self.cut+=1
        self.known={}
    def publish(self,owner,v):
        if owner in self.known:raise Unassembled('double exported owner field')
        e=Block(owner,self.cut,self.context,v)
        self.known[owner]=e
        return e
    def check(self,blocks):
        d={z.owner:z for z in blocks}
        if len(blocks)!=len(d) or set(d)!=set(Owner):
            raise Unassembled('wrong product arity')
        if any(z.session is not self.context or z.cut!=self.cut or
               self.known.get(k) is not z for k,z in d.items()):
            raise Unassembled('not from the one current source cut')
        return tuple(d[o].payload for o in Owner)

def interpret(rows):
    effect,radio,registry=rows
    x=dict(effect)
    fiber,credits=radio
    epoch,reach=registry
    return x,fiber,credits,tuple(set(s) for s in reach),epoch

def source_rows(scope,x,fiber,credits,epoch,reach):
    return (
      scope.publish(Owner.ACTUATOR,tuple(sorted((k,tuple(v) if isinstance(v,list) else v)
              for k,v in x.items()))),
      scope.publish(Owner.RADIO,(fiber,tuple(credits))),
      scope.publish(Owner.ROUTE,(epoch,tuple(frozenset(r) for r in reach))),
    )

def retained_test_values(before,now):
    """Lift an old fact into a newly observed binding, never reuse its stamp.

    The consumer's contract here reads the whole actual exported payload.
    Exact payload equality is sufficient for those tests under this one
    fixed owner interface. New observers may read further distinctions.
    """
    if before.owner!=now.owner or before.session is not now.session or before.cut>=now.cut:
        raise Unassembled('no qualified dependency correspondence')
    return before.payload==now.payload
