"""Future guarantee admission at the owner; historical settlement is separate."""
from dataclasses import dataclass,replace
from itertools import product
from synth import bind, State
from activation import SCOPE,txn
from pathlib import Path
import sqlite3,json,os

@dataclass(frozen=True)
class QualifiedPrefix:
    scope:tuple
    cut:int
    watermark:int
    installed: str
    observed: str

def prepare(provider,cases,prefix,budget):
    search=bind(provider,budget)
    # A later proposal cannot identify the hidden world or change the
    # actually-installed root; only the qualified observed prefix can.
    states=set()
    prior_paid=True
    for c in cases:
        for q in (False,True):
            p=provider.advance(State(1,c,q),prefix.installed,budget)[0]
            if p.observed!=prefix.observed: continue
            if p.stopped: prior_paid=False
            elif q:states.add(p)
    if not states or not prior_paid:return None
    belief=frozenset(states)
    win=search.make('visible','qualified')(belief)
    assert win==search.direct(belief,'qualified','visible')
    return win[0] if win else None

def request(db,claim,prefix,provider,cases,budget,die=False):
    # This scope registers the authoritative producer and expected cut.
    # Delivery-/clock-/authority law is a prior qualification premise.
    with sqlite3.connect(db,isolation_level=None) as d,txn(d):
        if prefix.scope!=SCOPE:return ('unqualified',None)
        active=d.execute('select epoch from audit where name=?',(SCOPE[0],)).fetchone()
        if active is not None:return ('inherited',active[0])
        if (claim,prefix.scope,prefix.cut,prefix.watermark)!=(8,SCOPE,2,8):
            return ('unqualified',None)
        if d.execute('select version from grant').fetchone()[0]!=claim:
            return ('unqualified',None)
        if d.execute('select 1 from sealed where name=?',(SCOPE[0],)).fetchone():
            return ('sealed',None)
        plan=prepare(provider,cases,prefix,budget)
        if plan is None:return ('unsupported',None)
        d.execute('insert into audit values (?,?)',(SCOPE[0],claim))
        d.execute('insert into installs values (?,?,?)',(SCOPE[0],claim,plan))
    if die:os._exit(73)
    return ('active',plan)

def installed_plan(db):
    with sqlite3.connect(db) as d:
        return d.execute('select plan from installs').fetchone()
