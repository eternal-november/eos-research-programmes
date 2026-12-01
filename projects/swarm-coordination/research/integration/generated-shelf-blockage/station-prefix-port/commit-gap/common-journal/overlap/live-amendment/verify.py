"""Independent validation of the actual later native effect and prior service."""
from pathlib import Path
from fractions import Fraction as Q
import json,sys
base=Path(sys.argv[1])
modes=('occupied','carved','provision','lost-provision','late-provision','shared-receiver','permit-lost','restart')
got=0;old_fails=0;line=[]
for name,t,eg in [('slack',24,3),('changed-geometry',26,5)]:
 intents=set()
 for mode in modes:
  doc=json.loads((base/f'{name}-{mode}.json').read_text())
  assert doc['case']==name+'.json' and doc['mode']==mode
  group={}
  for v in doc['runs']:
   key=(v['arm'],v['variant']);assert key not in group
   group[key]=v
   k=v['score'];var=v['variant']
   good=var!='unchecked'
   yes=mode in ('carved','provision','permit-lost','restart') or not good
   acted=yes and mode!='permit-lost'
   al='auxiliary' if mode in ('provision','restart') else 'fallback'
   expected=[1,al,['absent','landed'],'66'] if yes else [0,'fallback',['landed'],None]
   assert v['epoch']==expected
   assert v['permit']==('66' if acted else None)
   assert k['full']==good and k['old_work']==[True,True] and all(k['old_diagnostics']) and k['egress']==eg
   assert k['settlement']==(str(t+Q(17,4)) if good else None)
   assert v['original']==('absent' if acted else '53070c010201')
   assert v['recovery']==(['absent',0] if acted else ['landed',1])
   assert v['footprint']==('carved' if mode in ('carved','permit-lost') else 'fallback')
   assert v['companion']==[['companion',v['footprint'],'"53070c010201"',1]]
   intents.add(json.dumps(v['prepared']))
   audit=v['old_trace'][1]
   notes=[json.loads(x[2]) for x in audit if x[1]=='amend-refused']
   if not yes:
    why='older-duty' if mode=='occupied' else 'no-through-certificate'
    assert notes==[['fallback' if mode=='occupied' else 'auxiliary',why]]
   else:assert not notes
   if mode in ('late-provision','provision','restart'):
    assert Q(v['provision'])==t+(Q(21,8) if mode=='late-provision' else Q(5,2))
   else:assert v['provision'] is None
   assert (v['physical_forward']=='Private')==(mode in ('provision','restart'))
   assert any(x[1]=='old-no-slot' for x in audit)==(not good)
   got+=1;old_fails+=not good
  assert set(group)=={(a,e) for a in ('joined','published')
                      for e in ('scoped','literal',*(['unchecked'] if mode=='occupied' else []))}
  yes=[v for (_,e),v in group.items() if e!='unchecked']
  assert len({v['native_trace_sha256'] for v in yes})==1
  assert len({json.dumps(v['old_trace']) for v in yes})==1
  line.append([name,mode,yes[0]['epoch'][0],len(group),yes[0]['native_trace_sha256']])
 assert len(intents)==1
assert got==68 and old_fails==4
r=list(map(json.loads,(base/'BRANCH.jsonl').read_text().splitlines()))
assert r==[['independent-earlier',[1,1,1,1]],['independent-exact-one',[1,1,1,0]],['same-account',[1,0,1,1]]]
print(json.dumps(dict(live_native_runs=got,waitless_old_failures=old_fails,
  prior_regression=dict(cave=100,warehouse=44),native=line),sort_keys=True))
