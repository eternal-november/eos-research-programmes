"""Reference traces from the declared scenario law, with no dynamic imports."""
from itertools import product
import json

modes=('normal','offer-lost','charged','retimed','return-lost',
       'entrant-grant-lost','entrant-proof-lost','writer-exit','exit-and-erasure')
for effort,cap,prior,mode in product((3,0),(4,5,6,8,9),(False,True),modes):
    minimum={3:6,0:9}[effort]
    pay={3:2,0:5}[effort] if cap>=minimum else 0
    choice='retired' if pay and not prior and mode!='offer-lost' else 'performed'
    old_heard=mode not in ('charged','return-lost','exit-and-erasure')
    old_state=({'retired':'retirement-due','performed':'exercise-due'}[choice] if old_heard else None)
    booked=old_state=='retirement-due'
    executed=booked and mode!='entrant-grant-lost'
    heard=executed and mode!='entrant-proof-lost'
    old_amount=pay if booked else (4 if old_heard else max(4,pay))
    rows=[['old',old_state or ('option-held' if pay else 'exercise-held'),old_amount,pay]]
    if booked:rows.insert(0,['new','operation-due' if heard else 'operation-held',4,4])
    print(json.dumps(dict(case=(effort,cap,prior,mode),tender=f'57070c0101{pay:02x}' if pay else None,
               source_choice=choice,old_received=old_state,entrant=executed,entrant_received=heard,
               backed=old_amount+(4 if booked else 0),rows=rows)))
for e,b in ((3,1),(0,4)):
    print(json.dumps(dict(control='exact-indifference',cost=e,amount=b,source='performed')))
