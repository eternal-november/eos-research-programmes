"""Exact policy identification and joint risk from separately matched native rows."""
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
import json,sys
file=Path(sys.argv[1])
obs={}
for ln in file.read_text().splitlines():
    r=json.loads(ln)
    c=tuple(r['case'])
    assert c not in obs
    obs[c]=r['source']
assert len(obs)==34

def laws(p):
    # The fixed law is over actual types, route fate and the separately
    # independent offer erasure. Both possible worlds share their marginals.
    w={}
    for stock in (3,0):
        good=p if stock==3 else 1-p
        for L,a in ((True,good),(False,1-good)):
            for A,b in ((True,Q(3,4)),(False,Q(1,4))):
                if a:
                    w[stock,L,A]=a*b/2
    assert sum(w.values())==1
    assert sum(v for (k,L,A),v in w.items() if L)==Q(1,2)
    return w

def observed_record(r):
    # Protocol-visible data, not the harness's configured link flag.
    return tuple((k,tuple(v) if type(v) is list else v) for k,v in sorted(r.items()))

def visible(p,policy,early):
    s=Counter()
    for (k,L,A),m in laws(p).items():
        s[observed_record(obs[k,L,A,policy,early])]+=m
    return s

def risk(p,policy,early=False):
    # Compound failure is on one actual native episode; never add margins.
    return sum(m for (k,L,A),m in laws(p).items()
               if any(obs[k,L,A,policy,early]['obligation_failure']))

def old_link_given_low(p):
    raw=visible(p,'require',True)
    return 2*sum(m for r,m in raw.items() if (d:=dict(r))['stamp_received']==2 and d['old_got'])

assert visible(Q(0),'require',False)==visible(Q(1),'require',False)
assert visible(Q(0),'require',True)!=visible(Q(1),'require',True)
cap=Q(3,4)
for i in range(13):
    p=Q(i,12)
    assert old_link_given_low(p)==p
    ordinary=risk(p,'fallback')
    assert ordinary==1-Q(3,8)*p
    assert (ordinary<=cap)==(p>=Q(2,3))
    assert risk(p,'require')==1
    assert risk(p,'require',True)==Q(5,8)
    print(str(p),str(ordinary),int(ordinary<=cap))
assert all(obs[3,L,True,'fallback',False,True]['old_got']==L and
           obs[3,L,True,'fallback',False,True]['obligation_failure'][1] for L in (False,True))
print('ambiguous historical late traces; earlier authorized report identifies the source pairing')
print('the exact older sender charge at equality eliminates the second scoped return')
