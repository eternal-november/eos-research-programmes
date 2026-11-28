"""Test transport to the P-eight-byte amendment, on the identical prefixes."""
import runpy
import sys
import json
script, original, amended = sys.argv[1:]
sys.argv=[script,original]
ns=runpy.run_path(script,run_name='__main__')
pre, after, output, full_audit, witness = (ns[k] for k in ('rows','observed','output','full_audit','witness'))
late={tuple(x['case']):x for x in map(json.loads,open(amended))}
assert len(late)==len(pre)==384
strip=lambda r:{k:v for k,v in r.items() if k!='probes'}
for x in pre:
    case=tuple(x['case']);y=late[case]
    assert strip(x)==strip(y)
    for p,q in zip(x['probes'],y['probes'],strict=True):
        i,s,r,t,d=q[:5]
        assert q[:5]==p[:5]
        k,n=(12,8) if s else (4,4)
        charge=n if t+n<=k else 0
        assert q[-2:]==[charge,int(charge>0 and d+n<=k)]
def widened(x):
    return after(late[tuple(x['case'])])
pair=witness(output,widened,lambda x:x['actual']>0)
assert pair, 'no successful prefix exposed a transport failure'
x,y=pair
for j,(a,b) in enumerate(zip(widened(x),widened(y),strict=True)):
    if a!=b:
        u=late[tuple(x['case'])]['probes'][j]
        v=late[tuple(y['case'])]['probes'][j]
        print('same-old-joint-profile-new-response',x['case'],y['case'],full_audit(x),u,v)
        break
print('widened-joint-classes',len({(output(x),widened(x)) for x in pre}))
