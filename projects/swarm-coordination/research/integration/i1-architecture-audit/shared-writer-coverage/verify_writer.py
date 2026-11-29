"""Reference-model positive envelope and matching at the original writer."""
from collections import defaultdict
from copy import deepcopy
from dataclasses import dataclass,replace
from itertools import product
import json,sys
from pathlib import Path

@dataclass(frozen=True)
class State:
    key: str
    body: tuple|None
    scope: frozenset
    settled: bool

def handle(s,peer,key,body,kind):
    grant=kind=='exact-history' and peer in s.scope
    valid=grant and body is not None and s.key==key and s.body==body
    return valid,replace(s,settled=s.settled or valid)

def transition(t):
    before=t['before'];after=t['after']
    raw0=before[0] if before else None
    raw1=after[0] if after else None
    assert raw0==raw1
    assert t['before_scope']==t['after_scope']
    assert t['body']==t['after_body']
    s=State(t['key'],None if t['body'] is None else tuple(t['body']),
            frozenset(t['before_scope']),bool(before and before[1]))
    takes,new=handle(s,t['sent_peer'],t['reply_key'],tuple(t['reply_body']),t['kind'])
    assert takes==t['accepted'] and new.settled==bool(after and after[1])
    return takes

def selected_bound(root):
    wa=json.loads((root/'warehouse.json').read_text())
    br=json.loads((root/'brake.json').read_text())
    raw=[json.loads(line) for line in (root/'entry.jsonl').read_text().splitlines()]
    # Separate replay data by actual temporary source paths, not by outcome.
    keyed={}
    # Reject plausible-looking audit transplants. Start from an actual
    # accepted row, keep everything not named, and do not re-run in plant.
    witness=next(r for r in raw if r['accepted'])
    def wrong_epoch(r):
        r['before_scope']=r['after_scope']=['Q@offline']
    def change_body(r):
        r['after'][0]+= ' altered'
    def replace_query(r):
        r['reply_key']+=' another-task'
    for fault in (wrong_epoch,change_body,replace_query):
        bad=deepcopy(witness);fault(bad)
        try:transition(bad)
        except AssertionError:pass
        else:raise AssertionError('false writer evidence accepted')
    for r in raw:
        k=(r['mission'],r['case'])
        assert k not in keyed
        keyed[k]=r
        transition(r)
    expected_calls=set()
    counts=defaultdict(int)
    warehouse_cases=[(i,side,old,change) for i,(side,old,change) in enumerate(product(
           ('north','south'),('old','setup'),('stay','move','relay-lost','move-empty','revoke-at-commit','early-stop')))
                     if change!='early-stop' or old=='setup']
    assert len(wa)==len(warehouse_cases)==22
    for (i,side,old,change),row in zip(warehouse_cases,wa):
        assert row['history']==[side,old,change=='early-stop'] and row['variant']==change
        positive=change in {'stay','move'}
        # Derived from input capabilities (valid route, timely custody,
        # live recipient), not the measured row's settle bit.
        known_write=change in {'stay','move','revoke-at-commit'}
        assert row['settlement_attempt']==known_write
        if positive:
            assert row['motion_paid'] and row['side_paid'] and row['diagnostic']=='R:Base:d'
            assert row['first']==7 and row['receive_budget_at_close']==64
            counts['warehouse positive maximal']+=1
        assert row['settled']==positive
        for a in ('common','direct','established'):
            k=('plant',f'{i}-{a}')
            if known_write:
                expected_calls.add(k)
                w=keyed[k]
                assert transition(w)==positive
                assert w['reply_body']==row['report']==row['outcome'][1]
                assert w['sent_peer']==row['attempted_key']
                assert w['before_scope']==[row['active_key']]
            else:assert k not in keyed
    b_cases=[(i,str(i),j,c,path,lease,rival,False) for i,(j,c,path,lease,rival) in enumerate(product(
           (0,1),('steady','move','move-empty','effect-revoke','commit-revoke','late','missing'),
           (False,True),('observe','reserve'),(False,True)))]
    b_cases.extend((k,f'release{j}-{c}-{early}',j,c,True,'reserve',True,True)
        for k,(j,c,early) in enumerate(product((0,1),('move','move-empty'),(False,True)),112))
    assert len(br)==len(b_cases)==120
    for (i,tag,j,change,path,lease,rival,extra),row in zip(b_cases,br):
        assert row['phase']==change and row.get('release_check',False)==extra
        funded=(lease=='reserve') or not rival
        positive=change in {'steady','move'} and path and funded
        known_write=change in {'steady','move','commit-revoke'} and path and funded
        assert row['attempted_db']==known_write and row['paid']==positive
        assert row['side_effect']==[0,0,-1,2] and row['diagnostic']=='P:Base:d'
        if positive:
            assert row['issue']['cut']==row['effect_port']['cut']==10
            assert row['receive_debit']==64
            counts['brake positive maximal']+=1
        for a in ('shared','direct','established'):
            k=('actuator',f'{tag}-{a}')
            if known_write:
                expected_calls.add(k)
                w=keyed[k]
                assert transition(w)==positive
                assert w['before_scope']==[row['commit_epoch']]
                o=row['effect_port']['sent']['origin']
                assert w['sent_peer']==f"{o['name']}@{o['epoch']}"
            else:assert k not in keyed
    assert set(keyed)==expected_calls
    assert dict(counts)=={'warehouse positive maximal':8,'brake positive maximal':16}
    print(json.dumps(dict(counts)|{'actual checked writer transitions':len(keyed),
          'positive candidate/established source sets tied':True,'writer evidence mutations rejected':3},sort_keys=True))

if __name__=='__main__':selected_bound(Path(sys.argv[1]))
