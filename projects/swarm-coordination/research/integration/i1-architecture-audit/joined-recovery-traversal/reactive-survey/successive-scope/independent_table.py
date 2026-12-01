"""Closed-form expected source outputs, independent of either simulation arm."""
from itertools import product
import json
for i,(a,b,c,R) in enumerate(product((0,1),(0,1),('fresh','lost','stale'),('success','reply-lost'))):
    active=c=='fresh'; seq=((1,(0,4)),(2,(1,4)))
    if active:
        seq+=tuple(enumerate((((1,3),(1,2),(0,2)),((0,4),(0,3),(0,2)))[b],4))
    print(json.dumps(dict(i=i,first=a,current=b,cue=c,left_reply=R,moves=seq,local=active,
        second_report='580c01040201' if active else None,old_gate_released=R=='success')))
for a,b in ((0,1),(1,0)):
    print(json.dumps(dict(control='original retained reading',old=a,current=b,local=False,
                          refusal=('guard-refused',5,(0,2)))))
