"""Counterfactual target: exact returned O from observed recipient view, no side channel."""
from collections import defaultdict
from pathlib import Path
import json
import sys

def report(traces):
    groups=defaultdict(set)
    revealed=defaultdict(set)
    for key,steps in traces.items():
        side,branch,arm=key.split("-")
        if arm!="frozen":continue
        # Extract actual Base callbacks in the declared 3 attempted deliveries.
        wire=next(x for x in steps if x[0]=="wire")
        result=steps[-1][3][2]
        exact=next((t,tuple(json.loads(v))) for tag,t,v in result if tag=="O")
        programmed=wire[1].splitlines()
        observed=tuple((int(cmd.split()[0]),ret) for cmd,ret in zip(programmed,wire[2].splitlines(),strict=True)
                       if ret.split(":")[1:2]==["Base"])
        groups[observed].add(exact)
        revealed[(side,observed)].add(exact)
    assert groups=={():{(1,(0,2,2)),(5,(1,2,2)),(5,(2,2,2))}}
    assert {len(x) for x in revealed.values()}=={2}
    print("Base-only cue view: 3 exact O values; even with true side: 2 per view")

if __name__=="__main__":
    report(json.loads(Path(sys.argv[1]).read_text()))
