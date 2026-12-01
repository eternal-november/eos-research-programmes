"""Acceptance projection: compare entire native trace digests with the archived controls."""
from pathlib import Path
from hashlib import sha256
import json,sys

def rows(p):
    return [json.loads(r) for r in Path(p).read_text().splitlines()]

cave_cases=[('fixed',0,0),('move',0,0),('move',1,0),('move',1,1),
            ('split',0,0),('split',1,0),('third',0,0),('third',1,0)]
stations={'fixed','nomove','transferred','ticket-lost','split-old','split-new','third-old','third-new'}
cave_expected={(v['layout'],v['mode'],v['transfer'],v['lost']):v for v in rows(sys.argv[3])
               if (v['mode'],v['transfer'],v['lost']) in cave_cases}
warehouse_expected={(v['case'],v['outcome']):v for v in rows(sys.argv[4]) if v['case'] in stations}
seen=set();native=0
for p in Path(sys.argv[1]).glob('*.json'):
    v=json.loads(p.read_text())
    k=(v['case'],v['mode'],v['activate'],v['transfer_lost'])
    assert k not in seen
    seen.add(k)
    ref=cave_expected[k]
    assert ref['old_completed'] and ref['earlier_preserved']
    assert len(v['runs'])==4
    assert {(a['arm'],a['variant']) for a in v['runs']}=={(a,b) for a in ('joined','published') for b in ('literal','scoped')}
    for a in v['runs']:
        assert set(a['kept'])==set(ref['physical'])
        assert a['native_trace_sha256']==ref['native_trace']
        assert a['score']['full'] and a['score']['egress_status']=='verified'
        assert a['score']['old_work']==[True,True] and a['score']['old_diagnostics']==[True,True,True]
        native+=1
assert seen==set(cave_expected) and native==64
print('cave: 16 cases, 64 matched native arms; old report, diagnostics and egress preserved')
seen=set();native=0
for row in Path(sys.argv[2]).read_text().splitlines():
    v=json.loads(row)
    k=(v['case'],v['outcome'])
    assert k not in seen;seen.add(k)
    ref=warehouse_expected[k]
    assert ref['old_service'] and v['finish']==ref['finish']
    assert v['tape'][0]['rank']==ref['physical_committed']
    assert sha256(row.encode()).hexdigest()==ref['native_equal_trace']
    native+=2 # station source checks full scoped/literal equality before printing
assert seen==set(warehouse_expected) and native==32
print('warehouse: 16 cases, 32 matched native arms; exact rank and final delivery preserved')
