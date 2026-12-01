"""Independently score actual native output and journal; no completion by inference."""
from itertools import product
from pathlib import Path
from hashlib import sha256
import json,sys

p,q=map(Path,sys.argv[1:])
def load(f):
    return list(map(json.loads,f.read_text().splitlines()))
R=load(p); S=load(q)
D={(x['outcome'],x['available'],x['cap']):x for x in R}
T={(x['effect'],x['quality']):x for x in S}
pairs=(('inventory',5),('both',5),('lost',5),('late',5),('late',4),('inventory',4),('reuse',4),('separate',4))
assert len(D)==len(R)==16
assert set(D)=={(a,b,c) for a,(b,c) in product(('before','after'),pairs)}
N=[f'item{i}' for i in range(9,0,-1)]
for evidence,capacity in pairs:
    before=D['before',evidence,capacity]; after=D['after',evidence,capacity]
    assert before['prepared']==after['prepared']==[1,0,[1,45,'robot3',0,'["item9", "item8", "item7"]']]
    for b,what in ((before,'before'),(after,'after')):
        B=what=='before'
        assert b['frames'][0][0].startswith('45.125 Side P ')
        assert b['frames'][0][1][:3]==[1,1,'51']
        assert b['frames'][-1][0].startswith('201.875 P Side ')
        assert b['frames'][-1][1][:3]==[1,1,'53']
        assert all(role=='robot3' for t,role in b['holds'])
        one=b['tape'][0]
        if evidence in ('lost','late'):
            assert one['charged']==[0,0] and one['rank'] is None
        if evidence=='separate':
            assert one['charged']==[0,0] and one['rank'] is None
        if evidence=='reuse':
            assert one['charged']==[0,0] and one['reused'] and one['rank']==(0 if B else 3)
        progress=((capacity==5 and evidence in ('inventory','both')) or evidence in ('reuse','late'))
        assert (b['finish'] is not None)==progress
        received=[item for _,item in b['native']]
        if progress:
            assert received==N and b['state']==[2,9,None] and b['picks']==6
            assert b['finish']==((79 if evidence=='late' else 78) if B else (77 if evidence=='late' else 76))
            assert b['native'][0][0]==((48 if evidence=='late' else 47) if B else 45)
        elif B:
            assert not received and b['state'][:2]==[1,0] and b['holds']
        else:
            assert received==N[:3] and b['native'][0][0]==45 and b['state'][0]==1
        if evidence=='lost':assert b['state'][2]==b['prepared'][2]
    if evidence=='separate':
        assert before['frames'][1]==D['before','reuse',4]['frames'][1]
        assert after['frames'][1]==D['after','reuse',4]['frames'][1]
for avail in ('inventory','both','lost'):
    a,t=T['before',avail],T['after',avail]
    assert a['intent']==t['intent']
    assert a['initial_observation'][0]==t['initial_observation'][0]==[]
    assert not a['before_repair_effect'] and t['before_repair_effect']
    assert a['independent']==t['independent']==2
    assert a['initial_observation'][1]==-1 and t['initial_observation'][1]==t['cut']==25
    if avail=='both':
        assert a['resolution']==['absent',0] and a['current']==[1,0]
        assert t['resolution']==['landed',3] and t['current'] is None
        assert a['physically_completed']==t['physically_completed']==1 and a['reported']==t['reported']=='93'
        assert a['landed']==t['landed']
    else:
        assert a['resolution']==t['resolution'] is None
        assert a['reported']==t['reported'] is None
        assert a['physically_completed']==0 and t['physically_completed']==1
assert len(T)==len(S)==6
print(json.dumps(dict(partial_pairs=len(R),terminal_pairs=len(S),native_runs=2*(len(S)+len(R)),
    interval_before=78,interval_after=76,
    partial_sha256=sha256(p.read_bytes()).hexdigest(),terminal_sha256=sha256(q.read_bytes()).hexdigest()),sort_keys=True))
