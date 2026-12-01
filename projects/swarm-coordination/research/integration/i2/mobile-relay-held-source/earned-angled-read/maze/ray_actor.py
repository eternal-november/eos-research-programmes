"""An observing actor obtains only its actual notices and returned rays."""
import json,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from local_rays import H,DIRECTIONS,chosen,split
seen=False
left=DIRECTIONS
t=0
for line in sys.stdin:
    op,*vals=json.loads(line)
    if op=='start':
        assert not seen
        notice,D=vals;seen=True
        B=H[:-1] if notice=='52' else H
    else:
        d,obs=vals
        assert op=='measured' and d in left and seen
        B=split(B,d)[obs]
        left=tuple(i for i in left if i!=d)
        t+=1
    print(json.dumps(chosen(B,left,t,D)),flush=True)
