"""Exact compatible-completion intervals and same-view native countermodels."""
from pathlib import Path
from itertools import product
from collections import Counter
from fractions import Fraction as Q
import json,sys
from scipy.optimize import linprog

rows=list(map(json.loads,Path(sys.argv[1]).read_text().splitlines()))
by={tuple(x['key']):x for x in rows}
assert len(rows)==len(by)==132
assert sum(x['read']['protected'] for x in rows)==len(rows)-1
assert all(x['read']['offer'] is False and x['read']['admitted_probe'] is True
           for x in rows if x['key'][-1]=='intrusive')
assert set(by)==({(*a,m) for a in product((0,3),(False,True),(False,True),(False,True),(False,True))
                  for m in ('early-only','paired','deployment','late-paired')}
                 |{(3,e,False,True,True,'bad-timing') for e in (False,True)}
                 |{(3,True,d,True,True,'intrusive') for d in (False,True)})

def law(q):
    atoms={}
    # The high type still has an old first disclosure masking its old
    # report in deployment; its hidden channel values are unconsumed.
    for k,degree in ((0,5),(3,q)):
        for a,d,w in ((1,1,degree),(1,0,6-degree),(0,1,5-degree),(0,0,degree-3)):
            admitted=1 if a else 0
            for s,j in ((1,admitted),(0,w-admitted)):
                assert j>=0
                for e,n in ((True,3),(False,1)):
                    if j:atoms[k,e,bool(d),bool(a),bool(s)]=Q(j*n,64)
    assert sum(atoms.values())==1
    return atoms

def record(mode,key):
    # Entire protocol-visible native tape; never use the erasure flag
    # printed in the evaluator's send command as observed evidence.
    q=by[(*key,mode)]
    rows=[]
    for line,status in q['native']:
        t,s,d,p,_ground_truth,address=line.split()
        rows.append((t,s,d,p,address,*status))
    return json.dumps([q['read'],rows],sort_keys=True)

def visible(q,mode,policy='provided'):
    out=Counter()
    for (k,e,d,a,s),w in law(q).items():
        if policy=='all':s=True
        out[record(mode,(k,e,d,a,s))]+=w
    return out

def read_law(q,mode,force=False):
    p=Counter()
    for (k,e,d,a,s),m in law(q).items():
        if k!=3:continue
        r=by[k,e,d,a,True if force else s,mode]['read']
        p[(e,r['offer'],r['admitted_probe'],r['live'])]+=2*m
    assert sum(p.values())==1
    return p

def sharp(p,marginal=None):
    missing_a=sum(v for (e,a,s,d),v in p.items() if not s and a)
    missing_n=sum(v for (e,a,s,d),v in p.items() if not s and not a)
    observed=sum(v for (e,a,s,d),v in p.items() if s and d)
    both=sum(v for (e,a,s,d),v in p.items() if s and d and a)
    if marginal is None:return both,both+missing_a
    rem=marginal-observed
    assert 0<=rem<=missing_a+missing_n
    return both+max(Q(0),rem-missing_n),both+min(missing_a,rem)

def direct(view,marginal):
    # Unrestricted completion in all E x A x S cells; unlike the
    # compact formula, keeps early observations even in erased strata.
    worlds=list(product((False,True),repeat=4)) # e, a, s, d
    show=lambda h:(h[0],h[1],h[2],h[3] if h[2] else None)
    observed=sorted({show(h) for h in worlds},key=repr)
    A=[[int(show(h)==k) for h in worlds] for k in observed]
    b=[float(view.get(k,0)) for k in observed]
    if marginal is not None:
        A.append([int(d) for e,a,s,d in worlds]);b.append(float(marginal))
    obj=[int(a and d) for e,a,s,d in worlds]
    low,hi=(linprog([sign*x for x in obj],A_eq=A,b_eq=b,bounds=(0,None),
                    method='highs') for sign in (1,-1))
    assert low.success and hi.success
    result=Q(float(low.fun)).limit_denominator(10000),Q(float(-hi.fun)).limit_denominator(10000)
    assert result==sharp(view,marginal)
    return result

def age(q):
    p=law(q)
    return sum(m for k,m in p.items()
               if not all(by[(*k,'deployment')]['read'][n] for n in ('live','new_effect')))

assert visible(3,'early-only')==visible(5,'early-only')
assert visible(3,'paired')==visible(5,'paired')
assert visible(3,'paired','all')!=visible(5,'paired','all')
assert [age(q) for q in (3,5)]==[Q(13,16),Q(11,16)]
partial=read_law(3,'paired')
assert partial==read_law(5,'paired')
assert direct(partial,None)==(Q(1,8),Q(5,8))
assert direct(partial,Q(5,8))==(Q(3,8),Q(5,8))
def risk(q):return 1-q/2
for q in (3,5):
    p=read_law(q,'paired',True)
    assert direct(p,None)==(Q(q,8),Q(q,8))
    p=read_law(q,'late-paired',True)
    assert all(s==(not a) for e,a,s,d in p)
    assert direct(p,None)==(0,Q(3,4))
    assert direct(p,Q(5,8))==(Q(q,8),Q(q,8))
    print('law',q,'deployment',str(age(q)),'conditional joint',str(Q(q,8)))
p=read_law(3,'paired',True)
early=sum(v for (e,a,s,d),v in p.items() if e and a)
assert early==Q(9,16) and risk(early)==Q(23,32)
print('unqualified early substitution',str(risk(early)),'cap',str(Q(3,4)))
a,b=direct(partial,Q(5,8))
print('qualified marginal only: exact risk interval',str(risk(b)),str(risk(a)))
print('late permit selects away all successful offers; with exact marginal the complementary stratum suffices')
print('moving permit before offer destroys the offer; moving the first report later can erase the older diagnostic')
print('native pairs',len(rows),'matched native runs',2*len(rows))
