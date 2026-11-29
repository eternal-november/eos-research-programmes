"""Contextual source qualification for the old named effect, not a new action policy."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json

from reveal_source_cut import replay

def observers(row, deadline):
    # Every field is derived from the original source ledger. A later closure
    # can meet a service projection but cannot change the old decision key.
    original=tuple(x for x in row.installed if x[0]=='Q')
    closures=tuple(x for x in row.installed if x[0] in ('Q','Q2'))
    assert len(closures)==1
    return {
       'safe': not row.contact,
       'safe eventual closure': not row.contact and bool(closures),
       'on-time gate service': not row.contact and closures[0][1]<=deadline,
       'old exact receipt':row.original,
       'old installed effect':original,
       'used separate authority':row.retry is not None,
       'continued effect and timing':row.scope(),
    }

def driver():
    joined=replay()
    doors={g['gate']:g for g in map(json.loads,Path('PORTAL.jsonl').read_text().splitlines())}
    bans={}
    signatures=set()
    probability_checks=0
    for gate,cut in product((0,1),('before','after')):
        deadline=doors[gate]['hulls'][1][1]+75000  # existing service cut, gate only
        old=tuple(joined[gate,f,'wide','effect',cut] for f in range(2))
        assert old[0].request==old[1].request
        assert old[0].original[2]=='blocked' and old[1].original[2]=='closed'
        base=tuple(observers(row,deadline) for row in old)
        for c in ('wide','narrow','cumulative'):
            changed=tuple(joined[gate,f,c,'bounded',cut] for f in range(2))
            assert all(w.request==x.request for w,x in zip(old,changed))
            assert (changed[0].visible==changed[1].visible)==(c=='wide')
            after=tuple(observers(row,deadline) for row in changed)
            fails={k:tuple(f for f in range(2) if base[f][k]!=after[f][k])
                   for k in base[0]}
            if c in bans:assert bans[c]==fails
            else:bans[c]=fails
            for f,row in enumerate(changed):
                if row.retry:assert row.original[0]=='Q' and row.retry[0]=='Q2'
                assert not row.contact
            # For the actual observation, which exact reference decision can
            # be computed without actor access to the sealed physical clock?
            groups=defaultdict(set)
            for f,row in enumerate(changed):groups[row.visible].add(old[f].original[2])
            signatures.add((c,all(len(cell)==1 for cell in groups.values())))
            # Check a few exact probability points against TV computed on the
            # full paired native result, not against separately mixed marginals.
            for p,k in product((Q(0),Q(1,7),Q(1,2),Q(6,7),Q(1)),fails):
                prior=(1-p,p)
                a={(f,base[f][k]):prior[f] for f in range(2)}
                b={(f,after[f][k]):prior[f] for f in range(2)}
                value=sum(abs(a.get(w,0)-b.get(w,0)) for w in a.keys()|b.keys())/2
                assert value==sum(prior[f] for f in fails[k])
                probability_checks+=1
    assert bans['wide']['safe']==bans['wide']['safe eventual closure']==()
    assert bans['wide']['old exact receipt']==(1,)
    assert bans['narrow']['old exact receipt']==() and bans['narrow']['continued effect and timing']==(0,)
    assert all(not a for a in bans['cumulative'].values())
    assert signatures=={('wide',False),('narrow',True),('cumulative',True)}
    return {'deterministic source rows':len(joined),'paired probability checks':probability_checks,
       'mismatch phases by old observable':bans,
       'original reference verdict factors through old supplied observation':dict(sorted(signatures))}
if __name__=='__main__':print(json.dumps(driver(),sort_keys=True))
