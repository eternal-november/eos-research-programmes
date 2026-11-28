"""Finite consumer quotient, independently decoded from in-scope state."""
import json
import sys
from collections import defaultdict, Counter
from itertools import product

rows=[json.loads(l) for l in open(sys.argv[1])]
CU=tuple(product(range(3),range(2),range(3)))
assert len(rows)==384
bycase={tuple(x["case"]):x for x in rows}
assert len(bycase)==384
def freeze(x):return json.dumps(x,sort_keys=True,separators=(',',':'))
def audit(x):return (freeze(x['result']),x['tick_change'])
def full_audit(x):return (*audit(x),x['chosen'])
def observed(x):return tuple((c,d) for *_,c,d in x['probes'])
def output(x):return (full_audit(x),observed(x))
def raw(x):
    blocks=[]
    for i in range(3):
        v=[tuple(r) for r in x['probes'] if r[0]==i]
        t=tuple(next(r[3] for r in v if r[1]==s) for s in range(2))
        y=tuple(next(r[4] for r in v if r[2]==k) for k in range(3))
        assert all((r[3],r[4])==(t[r[1]],y[r[2]]) for r in v)
        blocks.append((t,y))
    return tuple(blocks)
def normalized(x):
    blocks=[]
    for t,y in raw(x):
        t=tuple(int(n==0) for n in t)
        y=tuple(int(n==0) for n in y) if any(t) else None
        blocks.append((t,y))
    return tuple(blocks)
def decode(blocks):
    return tuple(((4,12)[s]*blocks[i][0][s],
                  int(bool(blocks[i][0][s]) and blocks[i][1][r]))
                 for i,s,r in CU)
def invert(resp):
    blocks=[]
    for i in range(3):
        v=resp[6*i:6*i+6]
        t=tuple(int(v[3*s][0]>0) for s in range(2))
        assert all(v[3*s+k][0]==t[s]*(4,12)[s] for s,k in product(range(2),range(3)))
        y=tuple(v[3*t.index(1)+r][1] for r in range(3)) if any(t) else None
        blocks.append((t,y))
    return tuple(blocks)
def equivalent(left,right):
    lk=defaultdict(set);rk=defaultdict(set)
    for x in rows:
        lk[left(x)].add(right(x));rk[right(x)].add(left(x))
    assert all(len(a)==1 for a in (*lk.values(),*rk.values()))
def witness(coarse, fine, prefer=lambda x:True):
    groups=defaultdict(dict)
    for x in rows:
        if prefer(x):
            groups[coarse(x)].setdefault(fine(x),x)
    for group in groups.values():
        if len(group)>1:
            return list(group.values())[:2]
    return None

for x in rows:
    assert tuple(tuple(r[:3]) for r in x['probes'])==CU
    for i,s,r,tx,rx,charge,delivery in x['probes']:
        cap=(4,12)[s]
        assert (charge,delivery)==(cap*int(tx==0),int(tx==rx==0))
    assert decode(normalized(x))==observed(x)
    assert invert(observed(x))==normalized(x)

equivalent(normalized,observed)
equivalent(lambda x:(full_audit(x),normalized(x)),output)
for x in rows:
    other=list(x['case'])
    other[3]^=1
    assert x['case'][3] in (0,1)
    y=bycase[tuple(other)]
    assert {k:v for k,v in x.items() if k!='case'}=={k:v for k,v in y.items() if k!='case'}

for title,f in [('audit',audit),('station-audit',full_audit),('raw-radio',raw),
                ('radio-profile',normalized),('joint-audits-and-radio',output)]:
    print(title,len({f(x) for x in rows}))
print('probe-count',len(rows)*len(CU))
print('native-probe-outcomes',sorted(Counter(tuple(v['probes'][j][-2:]) for v in rows for j in range(len(CU))).items()))
old=witness(full_audit,observed,lambda x:x['actual']>0)
if not old:
    print('success-same-audit-different-diagnostic: none in this fixture at full probe sizes')
any_pair=witness(full_audit,observed)
assert any_pair
a,b=any_pair
k=next(j for j in range(len(CU)) if observed(a)[j]!=observed(b)[j])
print('same-audit-different-diagnostic',a['case'],b['case'],full_audit(a),a['probes'][k],b['probes'][k])
hw=witness(lambda x:(audit(x),normalized(x)),full_audit,lambda x:x['actual']>0)
assert hw, 'station-aware audit has no additional realized distinctions'
print('same-audit-and-radio-different-station',hw[0]['case'],hw[1]['case'],audit(hw[0]),[x['chosen'] for x in hw])
for j in range(3):
    groups={normalized(x)[j] for x in rows}
    print('cut',j,'classes',len(groups),'both-transmitters-blocked',sum(1 for x in rows if not any(normalized(x)[j][0])))
