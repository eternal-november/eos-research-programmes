"""Check consumed source observations and real settled effects, not recovery labels."""
from pathlib import Path
import sys,json,hashlib
from fractions import Fraction as Q
root=Path(sys.argv[1]);here=Path(__file__).resolve().parent
F='53070c010201'
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
assert sha(root/'WAREHOUSE.jsonl')=='3188604f2b4a14ef7065997cef6b06659a45c7c9bfa42abcee1ec1b26db9b611'
assert sha(root/'END.jsonl')=='fce9b1962a87e2ffba805a962eecced98c7681641628d13006b7a924c0e4fd3e'
methods={'scoped','literal'}
arms={'joined','published','published_recovery','published_coordination'}
case_count=0;lines=[]
for case,t,old,egress in [('slack',24,'A',3),('changed-geometry',26,'Surface2',5)]:
 prepared=set()
 for mode in ('before','after','queued','before-lost','after-lost','forward-lost'):
  source=root/(case+'-'+mode+'.json')
  d=json.loads(source.read_text())
  assert d['case']==case+'.json' and d['mode']==mode
  L=d['runs']
  assert len(L)==8 and {(v['arm'],v['method']) for v in L}=={(a,m) for a in arms for m in methods}
  assert len({v['native_trace_sha256'] for v in L})==1
  for v in L:
   prepared.add(json.dumps(v['job']))
   assert v['code']==sha(here/'effect_actor.py')
   assert v['old']==old and v['old']!=v['new'] and Q(v['cut'])==t
   s=v['score'];assert s['old_work']==[True,True] and all(s['old_diagnostics'])
   assert s['egress_status']=='verified' and s['egress']==egress
   success=mode in ('before','after','queued')
   assert s['full']==success and s['settlement']==(str(t+3) if success else None)
   assert v['alternate_used']==(mode=='before')
   assert v['old_native']==('absent' if mode.startswith('before') else F)
   seen=v['observer']
   if mode=='queued':
    assert [x[1:] for x in seen]==[[['absent',False],None],[[F,False],['landed',1]]]
    assert v['journal'][0][1][1]==str(t+Q(9,8))
   elif mode=='before':
    assert seen[0][1:]==[['absent',True],['absent',0]]
    assert v['journal'][0][1][1]==str(t+Q(19,8))
   elif mode in ('after','forward-lost'):
    assert seen[0][1:]==[[F,False],['landed',1]]
    assert v['journal'][0][1][1]==str(t+Q(9,8))
   else:
    assert seen[0][2] is None and len(v['journal'][0])==1
   assert s['tx']=={'before':104,'after':98,'queued':98,'after-lost':90,'before-lost':90,'forward-lost':92}[mode]
   assert s['rx']=={'before':80,'after':74,'queued':74,'after-lost':66,'before-lost':66,'forward-lost':67}[mode]
   assert len(v['scope'])==3
  case_count+=len(L)
  lines.append([case,mode,L[0]['native_trace_sha256']])
 assert len(prepared)==1 # equal durable intent across choices of actual effect
assert case_count==96
print(json.dumps(dict(warehouse_native_runs=44,cave_native_runs=96,native_cave_traces=lines),sort_keys=True))
