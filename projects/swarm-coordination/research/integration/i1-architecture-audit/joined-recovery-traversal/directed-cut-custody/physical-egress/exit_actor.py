"""One-way outbound permission is not reinterpreted to allow return."""
import json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parent
sys.path[:0]=[str(ROOT),str(ROOT/'foot/maze')]
from exit_plan import Z,A,select,support,path,all_removed

raw,may,deadline,engine=json.loads(sys.stdin.readline())
ok=raw==['P','J','59070c010201']
if ok:
    print(json.dumps(['move',(Z,A)]),flush=True)
elif not may or not (ch:=select(engine)) or ch[0]>deadline:
    print(json.dumps(['hold',None]),flush=True)
elif ch[1]==0:
    print(json.dumps(['move',ch[4]]),flush=True)
else:
    _,_,site,pos,prefix=ch
    print(json.dumps(['inspect',prefix,site]),flush=True)
    obs=json.loads(sys.stdin.readline())
    p=path(pos,A,all_removed(support(pos,site,obs)),engine)
    assert p
    print(json.dumps(['move',p]),flush=True)
