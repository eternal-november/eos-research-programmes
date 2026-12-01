"""Independent declared-source table, without importing the transport."""
from itertools import product
import json
cases=list(product((3,0),(False,True),(False,True),('require','fallback'),(False,True)))
cases += [(3,x,True,'fallback',False,True) for x in (False,True)]
for case in cases:
    cost,link,offer,policy,early,*extra=case
    need=5-cost
    sent=cost==0 or policy=='require'
    old_tx=early or not sent
    old_got=old_tx and link
    new_got=offer and not extra
    print(json.dumps(dict(case=case,source=dict(
        emission=f'62070c0101{need:02x}' if sent else None,
        stamp_tx=sent,stamp_received=need if sent else None,
        old_tx=old_tx,old_got=old_got,physically_old=True,
        tender=f'57070c0101{need if sent else 5:02x}',tender_tx=True,
        renewed=new_got,protected_diagnostic=True,obligation_failure=[not old_got,not new_got]))))
