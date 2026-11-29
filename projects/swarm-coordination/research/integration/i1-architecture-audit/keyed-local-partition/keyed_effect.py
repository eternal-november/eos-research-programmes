"""Use the frozen selector at the effect owner, not at the remote receiver."""
import json
import sys
from dataclasses import replace
import sqlite3
from contextlib import closing
from native import initial,first_rebind,transitions,view
from search import direct,advance
from controller import selector
from invoke import normalize
from worker_keyed import run

db,arm,reading=sys.argv[1:]
# The permission to decide locally is separate from the current plant
# grant for settling the duty. These are fixture runtime permissions.
with closing(sqlite3.connect(db)) as conn:
    scoped=conn.execute("select first,last from local_permit where name='recovery'").fetchone()
assert scoped is None or scoped==(2,5)
mode='timely' if reading=='current' else 'late'
raw=frozenset(z for v in transitions(first_rebind(initial()),'enter','normal')
              for z in (v,replace(v,work=v.work|2)))
key=run(db,'key',[])
assert key in ([],[1,[0,2,2]])
seen=normalize(run(db,'view',[mode]))
b=frozenset(z for z in raw if view(z,mode)==seen)
assert b
if arm=='frozen':
    choose=selector(mode,'normal',5)
else:
    def choose(q):
        for h in range(1,6):
            a=direct(q,'normal',mode,h)
            if a:return a[0]
        return None
a=choose(b) if scoped else None
trace=[]
if a is None:
    for t in range(2,6):
        assert run(db,'issue',[str(t),'wait','2'])=='applied'
else:
    for t in range(2,6):
        assert scoped[0]<=t<=scoped[1]
        a=choose(b)
        if a=='done':break
        assert a is not None and a!='done'
        trace.append(a)
        if t==4:
            # A retired effect grant cannot be used even by the local
            # component that currently has permission to plan.
            assert run(db,'issue',[str(t),a,'1'])=='denied'
        assert run(db,'issue',[str(t),a,'2'])=='applied'
        obs=normalize(run(db,'view',[mode]))
        cells=[z for z in advance(b,a,'normal',mode) if view(next(iter(z)),mode)==obs]
        assert len(cells)==1
        b=cells[0]
    assert choose(b)=='done'
    if key:
        before=run(db,'truth',[])
        assert run(db,'issue',['4','west','1'])==['historical',1,[0,2,2]]
        assert run(db,'truth',[])==before
_,_,receipts=run(db,'truth',[])
print(json.dumps([trace,receipts]))
