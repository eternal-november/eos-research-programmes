import json,sys
from collections import Counter,defaultdict

def load(p):
    xs=[json.loads(l) for l in open(p)]
    m={tuple(x["case"]):x for x in xs}
    assert len(xs)==len(m)==384
    return m
orig,staged,data=map(load,sys.argv[1:4])
m=Counter()
groups=defaultdict(dict)
full=lambda x:tuple(tuple(v[-2:]) for v in x)
for key,x in data.items():
    a,b=orig[key],staged[key]
    assert a=={k:v for k,v in x.items() if k not in ('branches','probes')}|{'probes':a['probes']}
    assert b['probes']==x['probes']
    assert len(x['branches'])==2
    tx,rx=next(v[3:5] for v in b['probes'] if v[:3]==[0,1,2])
    before=x['grant']
    opening=bool(x['motion']&2) and not (x['actual']==1 and x['chosen']==1)
    for i,h in enumerate(x['branches']):
        t,r,p=tx,rx,before
        trace=[]
        revs=[[1,3,before]]
        for g in (i,1-i):
            c=4*int(t+4<=12)
            s=int(c>0 and r+4<=12)
            trace.append([g,t,r,c,s])
            t+=c; r+=4*s
            if g and s:
                revs.append([2,p,p|2]);p|=2
        plan=opening and bool(p&2)
        m[(i,tuple(z[-1] for z in trace),plan)]+=1
        expected=[x['pre'][0]+x['tick_change']+1,1,2,2] if plan else None
        historical=x['old'] if x['settled'] else x['result']
        assert h==dict(begin=before,end=p,physical=opening,response=trace,
                       status="new" if plan else "blocked",new=expected,prior=historical,audit=historical,
                       accepted=len(revs)==2,revisions=revs,
                       newlaw=["pending-inspection:epoch8:{B}"] if plan else None),(key,h)
    h=x['branches'][0]
    if x['actual']==2 and not before&2 and opening and h['response'][0][-2:]==[4,1]:
        profile=(tuple(x['result']),x['chosen'],x['tick_change'],before,opening,
                 full(a['probes']),full(b['probes']))
        groups[profile].setdefault(h['status'],key)
print('frozen-prefixes',len(data),'live-cross-boundary-schedules',2*len(data))
print('order/delivery-per-attempt/new-physical-move',sorted(m.items()))
w=next(z for z in groups.values() if set(z)=={'blocked','new'})
for kind in ('new','blocked'):
    k=w[kind];x=data[k]
    print('equal-old-view-witness',k,'old-result',x['result'],'station',x['chosen'],'branch-results',x['branches'])
