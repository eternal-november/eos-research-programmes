"""Validate independent native effects, old duties, and the ordered receipt seam."""
import sys,json
from pathlib import Path
from hashlib import sha256

n=[f'item{i}' for i in range(9,0,-1)]
rows=list(map(json.loads,Path(sys.argv[1]).read_text().splitlines()))
D={(r['lag'],r['mode']):r for r in rows}
assert len(rows)==len(D)==27
for (lag,mode),r in D.items():
 cut=19+lag
 commands=r['radio']
 assert commands[0][0].startswith(f'{cut}.125 Side P') and commands[0][1][:3]==[1,1,'51']
 assert commands[-1][0].startswith('201.875 P Side') and commands[-1][1][:3]==[1,1,'53']
 assert commands[1][0].startswith(f'{cut}.25 ')
 assert commands[1][1][:2]==[1,1] and len(commands[1][1][2])==8
 assert r['picks']==(4 if mode=='erased' else 6)
 assert r['landed']==(n[:3] if mode=='erased' else n)
 assert len(r['suppliers'])==(1 if mode=='erased' else 2)
 assert r['receipts'][1][:2]==[3,46 if (lag,mode)==(25,'fresh') else 45]
 if mode=='erased':
    assert r['finish'] is None and r['grants']==[1,0,19] and not r['writer_refusals']
    continue
 assert r['finish'] in (76,77)
 expected=(cut if mode in ('fresh','current-on-old','restart-current') else cut+2 if mode=='stale-then-fresh' else cut+1)
 assert r['grants']==[2,0 if expected<45 else 3,expected]
 if mode=='unguarded-past':assert r['writer_refusals']==[[cut,1,0]]
 else:assert not r['writer_refusals']
 if mode in ('current-on-old','restart-current'):
    assert len(commands)==3 and r['wire'][0]['admitted']==3
 if mode=='restart-current':assert r['recovered']==r['receipts'][1:2]
 else:assert not r['recovered']
 if mode in ('busy','retry'):
    assert r['wire'][0]['charged']==[1,0]
 if mode=='stale-then-fresh':
    assert r['wire'][1]['charged']==[1,1] and r['wire'][1]['admitted'] is None
 if mode in ('past-on-old','foreign-on-old','separate-current'):
    assert r['wire'][0]['admitted'] is None and r['wire'][1]['delivered'] is None
assert D[25,'fresh']['finish']==77 and D[25,'busy']['finish']==D[25,'retry']['finish']==76
assert D[25,'fresh']['suppliers'][1][2][0][1]==n[:3]
assert D[25,'busy']['suppliers'][1][2][0][1]==n[3:6]
assert D[26,'current-on-old']['finish']==76 and D[26,'separate-current']['finish']==77
for lag in (26,27):
 assert D[lag,'current-on-old']['radio'][1]==D[lag,'separate-current']['radio'][1]
 assert D[lag,'current-on-old']['wire'][0]['old_exact']==D[lag,'foreign-on-old']['wire'][0]['old_exact']
print(json.dumps(dict(paired=len(rows),native_runs=len(rows)*2,refused_stale_cas=2,after_commit_restarts=2,
 shared_same_old=dict(current=D[26,'current-on-old']['finish'],separate=D[26,'separate-current']['finish']),
 exact_trace_sha256=sha256(Path(sys.argv[1]).read_bytes()).hexdigest()),sort_keys=True))
