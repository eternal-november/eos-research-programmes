"""Check real native effects, initial observation equivalence and continued service."""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
import json,sys
root=Path(sys.argv[1])
source=Path(__file__).with_name('effect_actor.py')
assert sha256((root/'WAREHOUSE.jsonl').read_bytes()).hexdigest()=='3188604f2b4a14ef7065997cef6b06659a45c7c9bfa42abcee1ec1b26db9b611'
assert sha256((root/'END.jsonl').read_bytes()).hexdigest()=='fce9b1962a87e2ffba805a962eecced98c7681641628d13006b7a924c0e4fd3e'
modes=('disjoint-guaranteed','same-slot','ambiguous-present','ambiguous-absent','carved-present','carved-absent',
       'observed-present','observed-absent')
follows=0;controls=0;result=[]
for name,t,first,egress in [('slack',24,'A',3),('changed-geometry',26,'Surface2',5)]:
 issued=set()
 for mode in modes:
  d=json.loads((root/f'{name}-{mode}.json').read_text())
  assert d['mode']==mode and d['case']==name+'.json'
  group={}
  for x in d['runs']:
   method=x['method'];s=x['score'];k=x['arm']
   assert k in ('joined','published') and (k,method) not in group
   group[k,method]=x
   assert x['code']==sha256(source.read_bytes()).hexdigest() and x['first']==first
   issued.add(json.dumps(x['intent']))
   assert s['old_work']==[True,True] and all(s['old_diagnostics']) and s['egress']==(5 if mode=='same-slot' else egress)
   assert s['full']==(method!='instant') and x['counted_old']==int(method!='instant')
   assert x['first_old']==('absent' if mode.endswith('absent') else '53070c010201')
   expected=mode=='observed-present' or (method not in ('serial','instant') and
       mode in ('disjoint-guaranteed','carved-present','carved-absent')) or method=='instant'
   assert bool(x['companion'])==expected
   assert len(x['companion_journal'])==int(expected)
   if expected:
    want='separate-custody' if mode.startswith('carved') else 'fallback'
    assert x['companion']==want and x['companion_journal']==[['companion',want,'"53070c010201"',1]]
    if method=='scoped':follows+=1
   assert any(row[1]=='old-no-slot' for row in x['old_journal'][1])==(method=='instant')
   if method=='instant':
    assert mode=='ambiguous-absent' and s['settlement'] is None
    controls+=1
   else:assert Q(s['settlement'])==t+Q(17,4)
  compare=('scoped','literal','serial',*(['instant'] if mode=='ambiguous-absent' else []))
  assert set(group)=={(a,b) for a in ('joined','published') for b in compare}
  tied=[group['joined','scoped'],group['published','scoped'],group['joined','literal'],group['published','literal']]
  assert len({x['native_trace_sha256'] for x in tied})==1
  # The two methods only differ in proof construction, not state or effects.
  assert all(x['old_journal']==tied[0]['old_journal'] and x['companion_journal']==tied[0]['companion_journal'] for x in tied)
  if mode in ('ambiguous-absent','ambiguous-present','observed-absent','same-slot'):
   assert group['joined','scoped']['native_trace_sha256']==group['joined','serial']['native_trace_sha256']
  result.append([name,mode,bool(tied[0]['companion']),len(group),tied[0]['native_trace_sha256']])
 assert len(issued)==1
assert follows==16 and controls==4
print(json.dumps(dict(warehouse_native_runs=44,cave_native_runs=sum(r[3] for r in result),held_earlier_failures_without_reserve=controls,
     scoped_companion_effects=follows,flows=result),sort_keys=True))
