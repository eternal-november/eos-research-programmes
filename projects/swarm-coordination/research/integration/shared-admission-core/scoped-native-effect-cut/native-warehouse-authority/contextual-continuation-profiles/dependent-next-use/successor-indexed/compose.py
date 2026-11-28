"""Verify that the two native replies come from one ledger trajectory."""
from itertools import combinations_with_replacement, product
from collections import defaultdict
import sys,json

def read(path):
    rows=[json.loads(s) for s in open(path)]
    assert len(rows)==384
    bycase={tuple(x["case"]):x for x in rows}
    assert len(bycase)==384
    return bycase

D=tuple(product(range(3),range(2),range(3)))
S=tuple((j,k,d,e) for j,k in combinations_with_replacement(range(3),2)
        for d,e in product(range(3),repeat=2))
C=(0,16,17)                       # sixteenths of a second
pre=read(sys.argv[1])
seq=read(sys.argv[2])
K={}
S2={}
equality={}
comb={}
for case,row in seq.items():
    base=pre[case]
    public=(tuple(row['result'] or ()),row['tick_change'],row['chosen'])
    assert {k:v for k,v in row.items() if k not in ('probes','sequential')}=={
            k:v for k,v in base.items() if k!='probes'}
    assert tuple(tuple(a[:3]) for a in row['probes'])==D
    idx={}
    for full,short in zip(base['probes'],row['probes'],strict=True):
        j,s,d,t,r=short[:5]
        assert full[:5]==short[:5]
        charge=4*int(t+4<=(12 if s else 4))
        delivery=int(charge>0 and r+4<=(12 if s else 4))
        assert short[-2:]==[charge,delivery]
        idx[(j,s,d)]=short
    assert tuple(tuple(a[:4]) for a in row['sequential'])==S
    joint=[]
    for j,k,d,e,tx1,rx1,c1,a1,tx2,rx2,c2,a2 in row['sequential']:
        assert [tx1,rx1,c1,a1]==idx[(j,1,d)][3:]
        _,_,_,t,r,_,_=idx[(k,1,e)]
        live=C[k]-C[j]<=16
        assert (tx2,rx2)==(t+c1*live,r+4*a1*live*int(d==e))
        assert c2==4*int(tx2+4<=12)
        assert a2==int(c2>0 and rx2+4<=12)
        joint.append((c1,a1,c2,a2))
    from_row=lambda x:tuple(tuple(a[-2:]) for a in x['probes'])
    single=(public,from_row(base),from_row(row))
    double=tuple(joint)
    K[case]=single;S2[case]=double
    equality.setdefault(single,set()).add(double)
    if row['actual']:
        comb.setdefault(single,{}).setdefault(double,case)
assert len(S)==54
groups=[g for g in comb.values() if len(g)>1]
assert groups
a,b=list(groups[0].values())[:2]
assert K[a]==K[b] and S2[a]!=S2[b]
split_by_success_after_successes=[i for i in range(len(S)) if S2[a][i][:2]==S2[b][i][:2]==(4,1)
       and S2[a][i][2:]!=S2[b][i][2:]]
assert split_by_success_after_successes
# Explicitly use same-cut, same-destination C if reached: no reconfiguration.
goal=S.index((0,0,2,2))
if goal not in split_by_success_after_successes: goal=split_by_success_after_successes[0]
print('prefixes',len(seq),'native-pairs',len(seq)*len(S),'native-two-operation-attempts',len(seq)*len(S)*2)
print('single-profiles',len(equality),'two-step-profiles',sum(map(len,equality.values())),
      'single-fibers-split',sum(len(v)>1 for v in equality.values()))
print('positive-witness',a,b,'first-record',K[a][0])
print('two-operations',seq[a]['sequential'][goal],seq[b]['sequential'][goal])
print('columns',('time-1','time-2','receiver-1','receiver-2','tx-live-1','rx-live-1',
                 'fresh-charge-1','delivery-1','tx-live-2','rx-live-2','fresh-charge-2','delivery-2'))
