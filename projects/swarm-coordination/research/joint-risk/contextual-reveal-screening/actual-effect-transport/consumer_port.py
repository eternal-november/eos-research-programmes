"""Guard transport of named old effects at the existing pending-query interface."""
from collections import defaultdict
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import json

from reveal_source_cut import replay,follow
from qualify_effect import observers

def installed_contract(forecasts,portals):
    # The assembly owns the reference rule and the declared horizon. The
    # consuming observer cannot drop hidden phase rows to keep a claim.
    tests=defaultdict(list)
    for (gate,phase,scope,law,restart),candidate in forecasts.items():
        if law!='bounded':continue
        g=portals[gate]
        ref=forecasts[gate,phase,'wide','effect',restart]
        assert ref.request==candidate.request
        deadline=g['hulls'][1][1]+75000
        a,b=observers(ref,deadline),observers(candidate,deadline)
        # Use actual Pending/Hold and real recorded Echo. No phase, absolute
        # time, later receipt, or solved decision is visible at use.
        key=(candidate.request,tuple(sorted(map(tuple,g['hulls']))),candidate.visible)
        tests[key].append(frozenset(k for k in a if a[k]==b[k]))
    return {k:frozenset.intersection(*sets) for k,sets in tests.items()}

def check():
    truth=replay()
    portals={g['gate']:g for g in map(json.loads,Path('PORTAL.jsonl').read_text().splitlines())}
    port=installed_contract(truth,portals)
    n=0
    with TemporaryDirectory() as tmp:
        p=Path(tmp)
        for gate,phase,mode,death in product(
             (0,1),(0,1),('wide','narrow','cumulative'),('before','after')):
            g=portals[gate]
            old=truth[gate,phase,'wide','effect',death]
            new=truth[gate,phase,mode,'bounded',death]
            assert old.request==new.request
            key=(new.request,tuple(sorted(map(tuple,g['hulls']))),new.visible)
            claims=port[key]
            assert 'safe' in claims and 'safe eventual closure' in claims
            assert ('old exact receipt' in claims)==(mode!='wide')
            assert ('continued effect and timing' in claims)==(
                mode=='cumulative' or (mode=='narrow' and phase==1))
            # Forbid the ambiguous old-history claim before actuating Q.
            # The independent maintenance effect uses its original owner.
            got=follow(p/str(n),g,phase,mode,'bounded',death,
                authorize=lambda pending,holds,seen: 'old exact receipt' in
                    port.get((pending,holds,seen),frozenset()))
            if got is None:assert mode=='wide'
            else:assert got.original==old.original
            n+=1
    return n
if __name__=='__main__':
    print(check(),'existing consuming rows; ambiguous old claim withheld before actuation')
