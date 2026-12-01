"""Cross-profile source/order assertions, independent of release implementation."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
import json,sys
p=Path(sys.argv[1])
rows=list(map(json.loads,(p/'survey.jsonl').read_text().splitlines()))
seen=set()
for r in rows:
 key=(r['card'],r['mode'],r['second'],r['older'])
 assert key not in seen
 seen.add(key)
 for name,a in r['arms'].items():
  mode=r['mode']
  positive=mode in ('compatible','timed') and name!='blanket'
  assert a['local']==positive and a['report']==('580c01040201' if positive else None)
  success=r['older']=='success'
  assert a['preserved']==[[success,True],success]
  ev=a['events'];assert len(ev)==(6 if positive else 3)
  byop={k:Q(t) for k,t,v in ev if k!='effect'}
  assert byop['apply']==byop['plan']
  expected=Q('33/8') if mode=='timed' and positive else Q('7/2') if mode=='timed' else Q('9/2')
  assert expected==byop['apply']
  uses=[Q(t) for k,t,_ in ev if k=='effect']
  assert uses==([4,5,6] if positive else [])
  if positive:assert uses[0]<byop['apply']<uses[1]
  assert len(a['motion'])==(5 if positive else 2)
 assert len({json.dumps({k:v for k,v in a.items() if k!='events'},sort_keys=True)
     for name,a in r['arms'].items() if name!='blanket'})==1
assert seen==set(product(('public-known.json','public-changed.json'),('compatible','timed','adverse','latent'),(0,1),('success','reply-lost')))
for family in ('slack','changed-geometry'):
 for mode in ('compatible','blanket','adverse','latent'):
  r=json.loads((p/(family+'-'+mode+'.json')).read_text())
  assert r['scope']==mode and len(r['arms'])==4
  assert len({x['native_trace_sha256'] for x in r['arms']})==1
  for a in r['arms']:
   s=a['score'];assert s['egress_status']=='verified' and s['old_work']==[True,True] and all(s['old_diagnostics'])
   t=Q(s['inspection']);positive=mode=='compatible'
   assert s['full']==positive and s['report_status']==('settled' if positive else 'owed')
   assert s['settlement']==(str(t+Q(17,8)) if positive else None)
   phys,=a['physical_scope'];assert phys['edge']==[[0,0],[0,1]]
   ev=phys['events']
   assert ev[:3][0][:2]==['admit' if positive else 'refuse',str(t)]
   assert ev[1:3]==[[op,str(t+Q(1,2)),'next'] for op in ('plan','apply')]
   assert ev[3:]==([['effect',str(t+Q(9,8)),phys['footprint']]] if positive else [])
print('128 survey arms: pointwise footprint and direct agree; 16 restored survey+report relative to exclusive hold')
print('32 cave arms: current own-source change executes in every model; 8 matched stacks restore report+egress where exclusivity refuses')
