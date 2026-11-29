from native import *
from search import make,direct
from itertools import product
import json

B=frozenset({first_rebind(initial())})
def classify(h,grade):
    m='local'
    f=make(m,grade,h)
    def cert(b):
        a=f(b); assert a==direct(b,grade,m,h); return a
    start=cert(B)
    assert bool(start)==(h==6 or grade!='all')
    b=frozenset(transitions(next(iter(B)),'enter',grade))
    assert len(b)==1 and view(next(iter(b)),m)[3]=='open'
    cut=cert(b)
    if grade=='all': assert cut==(('wait',) if h==6 else ())
    else: assert cut==(('right',) if grade=='north' else ('left',))
    return f,b,cut

def actual(f,b,side,first):
    b=frozenset(transitions(next(iter(b)),first,'all'))
    z=next(x for x in b if view(x,'local')[3]==side)
    assert len(b)==2 and z.phase==3 and z.work==4
    assert pos(z.image,D)==(4,4) and pos(z.image,S)==GATE
    j={4:2}; trace=[first]
    while z.work!=7:
        choices=f(frozenset({z}))
        if not choices:break
        a=choices[0];trace.append(a)
        y=transitions(z,a,side)[0]
        assert y.phase==z.phase+1
        for bit in (1,2):
            if y.work&bit and not z.work&bit:j[bit]=z.phase
        z=y
    return {'actions':trace,'receipts':j,'work':z.work}

for h,grade in ((5,'all'),(6,'all'),(5,'north'),(5,'south')):
    f,b,turn=classify(h,grade)
    if not turn:
        print('deadline 5 with genuinely future blockage: no strong policy')
        continue
    for side in ('north','south') if grade=='all' else (grade,):
        got=actual(f,b,side,turn[0])
        assert got['work']==7
        assert got['receipts']=={4:2,1:4 if h==6 else 3,2:h}
        print(h,grade,side,json.dumps(got,sort_keys=True))
# No source blockage is known at the earlier turn cut. Check all root
# choices against each forced future and against the actual tight budget.
_,b,_=classify(5,'all')
for act,side in product(menu(2),('north','south')):
    child=transitions(next(iter(b)),act,side)[0]
    outcome=make('local',side,5)(frozenset({child}))
    assert bool(outcome)==(act==('right' if side=='north' else 'left'))
print('exclusive feasible initial turns verified for both futures; waiting pays the side duty')
