from itertools import product
import json
tails=(((1,3),(1,2),(0,2)),((0,4),(0,3),(0,2)))
for i,(prior,old,panel,cue,late) in enumerate(product(((False,True),(True,False)),
                ('success','reply-lost'),range(2),('timely','retimed','too-late','lost','stale'),(True,False))):
    prefix=((1,(0,4)),(2,(1,4)))
    if cue=='timely':prefix+=tuple(enumerate(tails[panel],3))
    if cue=='retimed':prefix+=tuple(enumerate(tails[panel],4))
    local=cue in ('timely','retimed')
    print(json.dumps(dict(i=i,prior=prior,old=old,panel=panel,cue=cue,publication_slot=late,
                    moves=prefix,local=local,report='580c01040201' if local and late else None,
                    prior_release=old=='success')))
print('wait at first clear waypoint misses the four-move branch on a cut-3 cue')
