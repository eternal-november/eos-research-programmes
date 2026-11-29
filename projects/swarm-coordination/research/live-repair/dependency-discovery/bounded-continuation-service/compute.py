"""Finite strong stop continuation with explicit transition-evaluation fuel."""
from dataclasses import dataclass
from collections import Counter
from functools import lru_cache
from itertools import product
from native import menu,view,transitions,CAP

class OutOfFuel(Exception):pass

@dataclass
class Fuel:
    limit:int|None
    used:int=0
    def get(self,s,a):
        if self.limit is not None and self.used>=self.limit:raise OutOfFuel
        self.used+=1
        return transitions(s,a,"declared")

def state_order(s):
    return (s.phase,s.speeds,s.grip,s.lost,s.side,s.stopped)

def cells(rows,mode):
    r={}
    for s in sorted(set(rows),key=state_order):
        r.setdefault(view(s,mode),set()).add(s)
    return {o:frozenset(q) for o,q in r.items()}

def solve(b,mode,horizon,fuel,memo=False):
    def body(b):
        if all(s.work==7 for s in b):return ("done",)
        t=next(iter(b)).phase
        if t>horizon or any(s.stopped for s in b):return None
        for a in menu(t):
            successors=[]
            for s in sorted(b,key=state_order):
                branches=fuel.get(s,a)
                if not branches:break  # one counterexample invalidates this action
                successors.extend(branches)
            else:
                expr=cells(successors,mode)
                plan={}
                for o,n in expr.items():
                    v=check(n)
                    if v is None:break
                    plan[o]=v
                else:
                    return (a,plan)
        return None
    check=lru_cache(None)(body) if memo else body
    return check(b)

def validate(plan,b,mode,horizon,fuel):
    """Check only the supplied continuation, not all unchosen alternatives."""
    if plan==("done",):return all(s.work==7 for s in b)
    if not plan or any(x.stopped or x.phase>horizon for x in b):return False
    a,children=plan
    rows=[]
    for s in sorted(b,key=state_order):
        successors=fuel.get(s,a)
        if not successors:return False
        rows.extend(successors)
    here=cells(rows,mode)
    return here.keys()==children.keys() and all(
        validate(children[o],states,mode,horizon,fuel) for o,states in here.items())

def table_key(b,mode,horizon):
    return mode,horizon,tuple(map(state_order,sorted(b,key=state_order)))

def prepare(beliefs):
    # Enumerate only the disclosed source envelope. Store refusal as well
    # as positive witnesses; out-of-table cells do not imply impossibility.
    dictionary={};counts=Counter()
    for b,mode,h in beliefs:
        k=table_key(b,mode,h)
        if k in dictionary:continue
        f=Fuel(None)
        p=solve(b,mode,h,f,True)
        counts["synthesis_queries"]+=f.used
        if p is not None:
            f=Fuel(None);assert validate(p,b,mode,h,f)
            counts["validation_queries"]+=f.used
        dictionary[k]=p
    counts["rows"]=len(dictionary)
    return dictionary,counts
