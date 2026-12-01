from fractions import Fraction as Q
from pathlib import Path
import json,sys

spec={
 'split':([1,1],True,True,'84','87',Q(4)),
 'no-fence':([1,1],False,False,'84',None,Q(57,16)),
 'custody-release':([1,1],True,False,'84',None,Q(59,16)),
 'deferred':([1,1],True,True,None,'87',Q(19,4)),
 'inband':([1,0],False,False,'84',None,Q(71,16)),
 'loss-ack':([1,1],True,True,'84',None,Q(71,16)),
 'lost-return':([1,1],True,True,None,'87',None),
}
rows=[]
for path in Path(sys.argv[1]).glob('*.json'):
    obj=json.loads(path.read_text())
    k=obj['case'];mode=obj['mode']
    ingress,local,global_,early_return,notice,close=spec[mode]
    all_hashes=set();methods=set()
    assert len(obj['runs'])==4
    for arm in obj['runs']:
        sc=arm['score'];t=Q(sc['inspection'])
        assert arm['inbound']==ingress and bool(arm['local_stored'])==local
        if local:assert arm['local_stored']=='53070c010201'
        assert arm['return_right']==early_return and arm['old_ack']==notice
        assert arm['done']==(notice=='87')
        assert arm['close_cut']==(None if close is None else str(t+close))
        assert arm['old_delivery']==(str(t+Q(15,4)) if global_ else None)
        assert (arm['read_end'][0]=='spent')==(close is not None)
        assert arm['read_end'][1]==(1 if close is None else 2)
        assert arm['read_end'][2]==int(close is not None)
        assert arm['read_end'][3]==1 and arm['read_end'][4]==int(notice=='87')
        when=t+(Q(19,4) if mode in ('deferred','inband') else Q(7,2))
        assert Q(arm['scheduled'][1])==when
        assert (arm['scheduled'][0]=='Far')==(mode not in ('deferred','inband'))
        assert arm['prior'][0][3]==1
        assert sc['full']==global_ and sc['old_work']==[True,True] and sc['old_diagnostics']==[True,True,True] and sc['egress_status']=='verified'
        assert Q(arm['through'])==t+3
        assert sc['rifl_index_recovered']==sc['rifl_index_finished']==(arm['arm']=='published')
        all_hashes.add(arm['native_trace_sha256']);methods.add((arm['arm'],arm['variant']))
    assert len(all_hashes)==1 and methods=={(a,b) for a in ('joined','published') for b in ('literal','scoped')}
    rows.append((k,mode,dict(case=k,mode=mode,arms=4,old_stored=local,old_delivered=global_,
                    closed_after_inspection=None if close is None else str(close),
                    earlier_floors=True,native_trace=next(iter(all_hashes)))))
assert {(k,m) for k,m,_ in rows}=={(k,m) for k in ('slack.json','changed-geometry.json') for m in spec}
assert len(rows)==14
for _,_,d in sorted(rows): print(json.dumps(d,sort_keys=True,separators=(',',':')))
