"""Validate earned service and byte-level traces against the predeclared worlds."""
from pathlib import Path
from fractions import Fraction as Q
import json,sys

inputs=[
 ('fixed',0,0),('move',0,0),('move',1,0),('move',1,1),
 ('budget',0,0),('budget',1,0),('split',0,0),('split',1,0),
 ('third',0,0),('third',1,0),('both',0,0),('force',0,0),('force',1,0),
]
rows=[]
for p in Path(sys.argv[1]).glob('*.json'):
    r=json.loads(p.read_text())
    layout,mode,on,lost=(r[k] for k in ('case','mode','activate','transfer_lost'))
    assert layout in ('slack.json','changed-geometry.json') and (mode,on,lost) in inputs
    physically={'A','B'} if lost else {'A'} if on else {'B'}
    if mode=='both':physically=set()
    heard={'85':'A','86':'B'}
    cued=next(iter(sorted(physically)),None) if mode in ('move','split') else None
    chosen=('R' if mode=='third' else 'B' if mode in ('force','fixed') else cued)
    paid='J' if mode in ('fixed','force','budget','third') else 'Side' if mode=='split' else None
    earned=chosen=='R' or chosen in physically
    assert len(r['runs'])==4
    shas=set()
    methods=set()
    for v in r['runs']:
        assert set(v['kept'])==physically and v['old']=='30'
        assert set(v['closures'])=={'A','B'} and all(v['closures'][z]==(z not in physically) for z in ('A','B'))
        assert v['dest']==chosen and v['admitted']==paid
        assert heard.get(v['seen'])==cued
        assert v['proof_charge']==([1,1] if cued else [1,0] if mode in ('budget','third','force') else None)
        assert v['accepted']==(earned if chosen else None)
        assert len({tuple(x) for x in v['geometrical_ports']})==3
        assert v['prior'][0][3]==1
        sc=v['score']
        assert sc['full']==earned and sc['report_status']==('settled' if earned else 'owed')
        assert sc['egress_status']=='verified' and sc['old_work']==[True,True] and sc['old_diagnostics']==[True,True,True]
        assert sc['rifl_index_recovered']==sc['rifl_index_finished']==(v['arm']=='published')
        if earned:assert Q(sc['settlement'])<=31
        else:assert sc['settlement'] is None
        methods.add((v['arm'],v['variant']))
        shas.add(v['native_trace_sha256'])
    assert len(shas)==1 and methods=={(a,b) for a in ('joined','published') for b in ('literal','scoped')}
    rows.append((layout,mode,on,lost,dict(
        layout=layout,mode=mode,transfer=on,lost=lost,arms=4,physical=sorted(physically),
        cue=cued,decision=chosen,old_completed=earned,optional=paid,
        earlier_preserved=True,native_trace=next(iter(shas)))))
assert len(rows)==26 and len({x[:4] for x in rows})==26
for *_,row in sorted(rows):print(json.dumps(row,sort_keys=True,separators=(',',':')))
