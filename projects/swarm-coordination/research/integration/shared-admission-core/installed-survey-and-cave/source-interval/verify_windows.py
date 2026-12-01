"""Expected results from the declared physical law and verified source rows."""
from pathlib import Path
from fractions import Fraction as Q
import json,sys
out=Path(sys.argv[1])
survey=list(map(json.loads,(out/'survey.jsonl').read_text().splitlines()))
assert len(survey)==34
for r in survey[:-2]:
    mode=r['window'];first=1-r['panel'];trace=r['authority']
    assert trace[0]==['put','3',r['panel']]
    assert r['local']==(mode=='full') and bool(r['report'])==r['local']
    assert trace[-1][0]=='put' and trace[-1][2]==first
    assert Q(trace[-1][1])<=(Q(15,4) if mode=='blocked' else Q(25,4))
    if mode=='full':
        assert trace[1]==['lease','6',r['panel']] and trace[2]==['defer','7/2',first]
        assert trace[-1]==['put','49/8',first]
    elif mode=='first-only':
        assert trace[1]==['lease','4',r['panel']] and trace[2]==['defer','7/2',first]
        assert Q(trace[-1][1])>4
    else:assert trace[1]==['put','7/2',first]
assert sorted((r['control'],r['rejected'][1],r['old_work']) for r in survey[-2:])==[
    ('first-only',6,True),('none',6,True)]
all_cave=[]
for name in ('slack','changed-geometry'):
    for mode in ('held','short','none','no-right','unguarded'):
        r=json.loads((out/(name+'-'+mode+'.json')).read_text())
        assert r['scope']==mode and len(r['arms'])==4
        if all_cave:assert r['installation']==all_cave[0]['installation']
        all_cave.append(r)
        digests={x['native_trace_sha256'] for x in r['arms']}
        assert len(digests)==1, (name,mode,digests)
        for a in r['arms']:
            k=a['score']
            assert k['old_work']==[True,True] and all(k['old_diagnostics'])
            assert k['egress_status']=='verified'
            assert k['report_status']==('settled' if mode=='held' else 'owed')
            assert bool(k['selected'])==(mode in ('held','unguarded'))
            scope,=a['physical_scope']
            base=Q(k['inspection'])
            assert Q(scope[-1][1])<=base+Q(3,2)
            assert scope[-1][0]=='put'
            if mode=='held':
                assert Q(scope[-1][1])==base+Q(5,4)
                assert Q(k['settlement'])==base+Q(17,8)
            if mode=='unguarded':
                assert not k['custody'] and k['selected']
print('32 survey scenarios across three arms plus two actual interlock refusals; prior work preserved')
print('40 cave arms across two physical readings and five timing/scope regimes, all egress and older duties preserved')
print('one source interval writer and one receiver installation; earned receipts survive the subsequent owner change')
