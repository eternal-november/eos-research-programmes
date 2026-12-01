"""Independent expected schema for a finite contingent simulated quote game."""
import json
from itertools import product
for case in product((3,0),(6,9),('require','fallback'),('clear','charged','erased')):
    effort,cap,policy,mode=case
    need=5-effort
    high_fallback=policy=='fallback' and cap==9
    give=cap>=need+4 and not (high_fallback and need==2)
    seen=need if give and mode=='clear' else None
    amount=seen or (5 if high_fallback else 0)
    offer=f'57070c0101{amount:02x}' if amount else None
    x=f'62070c0101{need:02x}' if give else None
    if amount:
        data=[['new','operation-due',4,4],['old','retirement-due',amount,amount]]
        v=[amount+4,data]
    else:v=[4,[['old','exercise-due',4,0]]]
    print(json.dumps(dict(case=case,source=[x,seen,offer,'retired' if amount else 'performed',bool(amount)],reserve=v)))
print('a truthful cheap source record loses three credits versus strategic silence under the high fallback')
for publisher,mode,scope in product(('A','Side'),('clear','charged','erased'),(True,False)):
    heard=2 if publisher=='A' and mode=='clear' and scope else None
    amount=heard or 5
    print(json.dumps(dict(case='qualified-independent-publisher',source=publisher,physical=mode,
              recognized_scope=scope,heard=heard,offer=f'57070c0101{amount:02x}',done=True)))
