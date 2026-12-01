from pathlib import Path
from fractions import Fraction as Q
import json,sys
spec={
    'local':(None,0,6),
    'split':('Side',0,6),
    'forced':('J',0,6),
    'headroom':('J',0,5),
    'carried':(None,1,5),
    'forced-carried':('J',1,5),
    'split-carried':('Side',1,5),
}
records={}
files=sorted(Path(sys.argv[1]).glob('*.json'))
assert len(files)==28
for p in files:
    d=json.loads(p.read_text())
    layout,mode,lost=d['case'],d['mode'],d['permit_lost']
    assert layout in ('slack.json','changed-geometry.json') and type(lost)==bool
    k=(layout,mode,lost)
    assert k not in records
    place,used,size=spec[mode]
    drop=place=='J' and used+size+1>6
    result=not drop or lost
    trace={r['native_trace_sha256'] for r in d['runs']}
    assert len(trace)==1 and len(d['runs'])==4
    identities=set()
    for r in d['runs']:
        identities.add((r['arm'],r['variant']))
        sc=r['score']
        assert r['place']==place and r['old_local_debit']==used
        assert len(bytes.fromhex(r['offer_body']))==size
        assert r['seen']==(None if drop else '31' if lost else '30')
        assert r['permit']==(None if lost else '66')
        assert r['original']==('53070c010201' if lost else 'absent')
        assert r['decision']==('retry' if not drop and not lost else 'hold')
        assert r['proof_charge']==[1,int(not drop)] and r['proof_rx_total']==used+(size if place=='J' else 0)+int(not drop)
        assert Q(r['offer_cut'])<Q(r['proof_cut']) and Q(r['proof_cut'])-Q(r['offer_cut'])<1
        assert sc['full']==result and sc['report_status']==('settled' if result else 'owed')
        assert sc['egress_status']=='verified' and sc['old_work']==[True,True] and sc['old_diagnostics']==[True,True,True]
        assert r['companion'][0][3]==1
        assert sc['rifl_index_recovered']==sc['rifl_index_finished']==(r['arm']=='published')
        if result:assert Q(sc['settlement'])<=31
        else:assert sc['settlement'] is None
        if drop and not lost:assert r['old_trace'][0]==[[0,'0','origin',0,'[]']]
    assert identities=={(a,b) for a in ('joined','published') for b in ('scoped','literal')}
    records[k]=dict(case=layout,mode=mode,lost=lost,arms=4,place=place,older_complete=result,
                    earlier_floors=True,proof_rx=not drop,native_trace=next(iter(trace)))
assert set(records)=={(g,m,l) for g in ('slack.json','changed-geometry.json') for m in spec for l in (False,True)}
for key in sorted(records): print(json.dumps(records[key],sort_keys=True,separators=(',',':')))
