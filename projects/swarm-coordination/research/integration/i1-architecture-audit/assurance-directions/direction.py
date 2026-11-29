"""Two pinned source adapters to one-sided assurance. No new worlds."""
from importlib.util import spec_from_file_location, module_from_spec
from itertools import product
from pathlib import Path
import sys

def load(name,file):
    mod=module_from_spec(spec:=spec_from_file_location(name,file))
    spec.loader.exec_module(mod)
    return mod

warehouse,radio=map(lambda t:Path(t).resolve(),sys.argv[1:3])
sys.argv[1]=str(warehouse/'source')
sys.path.insert(0,str(warehouse))
motion=load('motion_replay',warehouse/'replay.py')
debit=load('debit_replay',radio/'replay.py')

# Get the policy sites from the original native local marker reads.
rows=[]
for h in range(3):
    grid=motion.plant(h)
    a,b=(motion.local(grid,i) for i in (0,1))
    have=tuple(bool(motion.actual_effect(h,(i,),False)) for i in (0,1))
    assert have==tuple(motion.possible(grid,i) for i in (0,1))
    rows.append(((0,a),(1,b),have))
assert rows==[((0,0),(1,0),(True,False)),
              ((0,1),(1,0),(True,True)),
              ((0,1),(1,1),(False,True))]

def legal(trace,x,y):
    _,_,enabled=trace
    return (x+y==1 and ((x and enabled[0]) or (y and enabled[1])))

# Each reduced clause is implied by all legal commands on its one
# validated native history; unchecked/fictitious joins cannot add clauses.
left,right=(0,1),(1,0)
clauses=[
    (0,{right:1}), # B is not eligible on its zero view.
    (2,{left:1}),  # A is not eligible on its one view.
    (1,{left:0,right:0}), # Both waiting leaves the required physical act undone.
]
for h,banned in clauses:
    a,b,_=rows[h]
    for x,y in product((0,1),repeat=2):
        if legal(rows[h],x,y):
            assert any({a:x,b:y}[k]!=v for k,v in banned.items())
keys=sorted({k for a,b,_ in rows for k in (a,b)})
for t in product((0,1),repeat=len(keys)):
    policy=dict(zip(keys,t))
    assert any(all(policy[k]==a for k,a in row.items()) for _,row in clauses)
    assert not all(legal(row,policy[row[0]],policy[row[1]]) for row in rows)
print('Three native history clauses refute the frozen exact-one interface.')

# For the radio case use the pinned independent rolling-debit evaluator
# that the original compiled broker matches on every concrete trace.
def passes(w,route,age):
    obs=debit.direct(w,route,age)
    return not any(x.startswith('missed:') for x in obs) and 'D@Base:152' in obs

even={w for w in range(8) if w.bit_count()%2==0}
odd=set(range(8))-even
outer=set(range(8))
assert not all(passes(w,'main','edge') for w in outer)
assert all(passes(w,'main','edge') for w in even)
assert passes(7,'spill','edge') and not passes(7,'main','edge')
bad={w for w in outer if not passes(w,'main','edge')}
assert bad=={7} and not bad&even and bad<=odd
# No support reconstruction is needed for the positive overapproximation
# checks once the complete range is known to contain all actual cases.
assert all(passes(w,'spill','edge') for w in outer)
assert all(passes(w,'main','old') for w in outer)
print('Outer failure is fictitious for the even law; same failure is a real witness for the odd law.')
print('Positive spill and expired-debit claims hold without reconstructing joint timing pairs.')
