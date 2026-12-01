"""Check original monitor independently of common engine receipts."""
from pathlib import Path
import sys,json
from installation import hashes
source,out=map(Path,sys.argv[1:3])
expected=list(map(json.loads,(source/'EXPECTED.jsonl').read_text().splitlines()))
events=('tight','slack','nominal-event','changed-geometry')
for j,event in enumerate(events):
    x=json.loads((out/(event+'.json')).read_text())
    assert x['installation']==hashes() and len(x['arms'])==4
    for arm in x['arms']:
        true=expected[j]['arms'][arm['arm']]
        assert arm['status']==true['status']=='measured'
        assert arm['score']==true['score']
        assert arm['native_trace_sha256']==true['native_trace_sha256']
        recognized=dict(arm['common_claims'])
        assert recognized['B'][0][0:2]==['settlement','53070c010201']
        assert recognized['B'][0][2]==true['score']['settlement']
        assert ('Side' in recognized)==(true['score']['egress_status']=='verified')
        if j==0:
            assert 'Side' not in recognized and arm['score']['report_status']=='settled'
        if arm['score']['custody']:
            relay=arm['score']['selected']
            assert [x[0] for x in recognized[relay]]==['custody','permit']
survey=list(map(json.loads,(out/'survey.jsonl').read_text().splitlines()))
assert len(survey)==5
for j,row in enumerate(survey):
    assert row['installation']==hashes() and len(row['arms'])==3
    for arm in row['arms']:
        real=j in (0,2,3)
        assert arm['actual_survey']==real and bool(arm['new_report'])==(j in (0,2))
        assert arm['right_separate'] and arm['old_gate_released']==(j in (0,2,3))
        assert bool(arm['stored']['J'])==(j!=4) and bool(arm['stored']['P'])==(j in (0,2))
        if j==4:assert not arm['motion']
        if j==3:assert arm['motion'] and arm['stored']['P']==[]
q=json.loads((out/'controls.json').read_text())
assert q.pop('installation')==hashes()
assert len(q)==5 and all(q.values())
print('one installed code/rule digest across 16 cave and 15 survey calibrated arms; original cave scores and native trace hashes unchanged')
print('native absent-authority, expired-scope, durable restart and foreign-role readback controls passed')
