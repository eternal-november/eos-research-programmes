"""Exact source reachability from the last common staging position."""
from pathlib import Path
import json,sys
from survey_card import configure
root=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(root/'foot/maze'))
import world as w
for n in ('public-known.json','public-changed.json'):
    card=json.loads(Path(__file__).with_name(n).read_text())
    home,way,goal,panels,_,stage=configure(w,root,card)
    blocked=[{e for e in w.E if w.block(*e,(p,),w.R)} for p in panels]
    ds=[w.distances(goal,q) for q in blocked]
    assert [d.get(stage) for d in ds]==[3,3]
    for j,bad in enumerate(blocked):
        one=[stage,*[v for v in w.base[stage] if w.edge(stage,v) not in bad]]
        worst=min(max(d.get(q,99) for d in ds) for q in one)
        assert worst>=3 # only two moves after end of first-edge-only interval.
    print(n,stage,'one observed-generation move cannot guarantee both 2-cut suffixes')
