"""Independent scope and transport outcome table for the revision runs."""
from itertools import product
import json
states=('no-amendment','prospective','live-rebook','live-too-late','live-fixed-old-window','live-erased')
for case in product((3,0),(False,True),(False,True),states):
    cost,path,first,scope=case
    applies=scope not in ('no-amendment','live-erased')
    direct=first or scope in ('live-rebook','live-fixed-old-window')
    delivered=scope!='live-fixed-old-window'
    record=('retirement-due' if direct else 'exercise-due') if delivered else None
    finish=direct and delivered
    old=cost==3 and path
    print(json.dumps(dict(case=case,source=dict(amend=(
        ('55' if scope=='prospective' else '54') if applies else None),
        retirement_receipt=record,old_service=old,new_service=finish,independent=True,
        first_terminal='retired' if direct else 'performed',risk_event=[not old,not finish]))))
