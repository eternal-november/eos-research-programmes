"""Compile a finite, staged admission proof from a joint source relation."""
from collections import defaultdict
from itertools import product
from typing import NamedTuple

A,B,H='A','Surface2','Private'
D='decline'
SELF='J'
class World(NamedTuple):
    past: int
    edit: int

def worlds(edits):
    return tuple(World(h,e) for h,e in product((0,1),edits))

def route(w):
    return (A,B)[w.past ^ w.edit]

def prefix(w,mode):
    if mode=='relative-early': return (w.past,w.edit)
    if mode=='relative-late': return (w.past,None)
    return (None,w.edit)

def late(w,a):
    # Always timely for exercising the old route; not for spending at admission.
    return "missing" if a==SELF else route(w)

def terminal(w,admission,recovery):
    return recovery==route(w) and recovery!=admission

def compiled(rows, mode, actions):
    """Admissions chosen on prefix classes; old sends on refined local classes."""
    cells=defaultdict(list)
    for w in rows: cells[prefix(w,mode)].append(w)
    out={}
    for obs,cell in cells.items():
        for act in (*actions,D):
            y=defaultdict(list)
            for w in cell:y[late(w,act)].append(w)
            choices={notice:next((p for p in (A,B) if all(terminal(w,act,p) for w in c)),None)
                     for notice,c in y.items()}
            if all(v is not None for v in choices.values()):
                out[obs]=(act,choices)
                break
    assert len(out)==len(cells)
    return out

def direct(rows, mode, actions):
    """Literal exhaustive possible policies, scored over all source histories."""
    order=tuple(dict.fromkeys(prefix(w,mode) for w in rows))
    for p in product((*actions,D),repeat=len(order)):
        first=dict(zip(order,p))
        second=tuple(dict.fromkeys((prefix(w,mode),late(w,first[prefix(w,mode)]))
                                   for w in rows))
        for c in product((A,B),repeat=len(second)):
            next_=dict(zip(second,c))
            if all(route(w)==next_[(prefix(w,mode),late(w,first[prefix(w,mode)]))]
                   and first[prefix(w,mode)]!=route(w) for w in rows):
                return {o:(first[o],{n:next_[o,n] for p,n in second if p==o}) for o in order}
    raise AssertionError('infeasible inherited duty')
