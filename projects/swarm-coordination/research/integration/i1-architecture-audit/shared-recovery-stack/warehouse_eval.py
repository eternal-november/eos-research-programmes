"""Evaluator and initialization only; never imported by the recovery rule."""
import sys
from pathlib import Path
from contextlib import closing
import json
plant,root,db,cmd=sys.argv[1:]
sys.path.insert(0,root)
import worker as w
# worker reads argv[1] for the warehouse native source at import.
with closing(w.j.connect(db)) as c:
    if cmd=='init':w.init(c)
    else:
        result=w.j.resolved(c,w.OLD)
        assert c.execute('select count(*) from receipt').fetchone()==(int(result is not None),)
        print(json.dumps({'result':result,'org':c.execute('select actor,generation,physical,phase from origins').fetchone(),
                          'side':w.plant.native(c).agents[3].x}))
