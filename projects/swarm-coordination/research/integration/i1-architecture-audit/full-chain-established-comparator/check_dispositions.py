"""Authorize only the bounded evidence rows; keep every original global row."""
from pathlib import Path
import csv, json, sys
from collections import Counter

def tsv(p):
    with open(p) as f:return list(csv.DictReader(f,delimiter='\t'))
root=Path(__file__).resolve().parent
census=tsv(root/'CENSUS.tsv')
assert len(census)==len({r['id'] for r in census})==110
assert all(r['architecture_status']=='open' for r in census)
scoped=tsv(root/'Closure_Scope.tsv')
assert len({r['id'] for r in scoped})==len(scoped)==12
assert {r['id'] for r in scoped} <= {c['id'] for c in census}
assert all(r['residual to full I1'].strip() for r in scoped)

w,b=(json.loads(Path(f).read_text()) for f in sys.argv[1:])
assert len(w)==22 and len(b)==120
# Scope and custody changes are observed after genuine transport, not based
# on tests that simply drop the input to the old worker.
assert sum(r['settled'] for r in w if r['variant']=='move')==4
for variant in ('move-empty','revoke-at-commit'):
    failed=[r for r in w if r['variant']==variant]
    assert len(failed)==4
    assert all(r['motion_paid'] and r['side_paid'] and r['remote_received']
               and not r['settled'] for r in failed)
assert all(r['callback']!='-' and r['attempted_key']!=r['active_key']
           for r in w if r['variant']=='revoke-at-commit')
# The same native packet string cannot prove the authority that will
# actually commit it; both source-managed producer types have this cut.
late=[r for r in b if r['phase']=='commit-revoke' and r['attempted_db']]
assert len(late)==6
assert all(r['effect_port']['raw']=='Q:Base:c' and r['commit_epoch']=='Q@4' and not r['paid']
           for r in late)
assert all(r['side_effect']==[0,0,-1,2] for r in b)
assert sum(r['phase']=='move' and r['paid'] for r in b)==10
print('12 bounded inventory witness overlays on 110 preserved IDs; no whole-row promotion.')
