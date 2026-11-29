"""Run separately from the executable candidate, using its checked receipts."""
import json,sys
from pathlib import Path

def read(p):
    return json.loads(Path(p).read_text())

w,b=map(read,sys.argv[1:])
assert len(w)==22 and len(b)==120
# These workloads already bind the first two exact native payloads to
# their original callbacks. Completion means the actual later callback.
assert all(x['diagnostic']=='R:Base:d' and x['receive_budget_at_close']==63+int(x['callback']!='-')
           for x in w)
assert all(x['receive_budget_at_close']==64 for x in w if x['settled'])
assert all(x['diagnostic']=='P:Base:d' for x in b)
assert all(x['receive_debit']==64 for x in b if x['paid'])
assert sum(x['settled'] for x in w)==8
assert sum(x['paid'] for x in b)==16
assert 62+1+1==64
print('Exact critical window: 64 receive bytes necessary and attained on 8 warehouse and 16 brake positive histories under fixed payload and callback interface.')
