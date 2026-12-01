"""Single runtime for both directions, limited to delivered scope and actual ray."""
from pathlib import Path
import sys,json
ROOT=Path(__file__).resolve().parent
sys.path[:0]=[str(ROOT),str(ROOT/'foot/maze')]
from typed_scope import A,Z,D,select,route,avoid,support

direction=sys.argv[1]
data=json.loads(sys.stdin.readline())
if direction=='out':
    permit,may,engine=data
    start,goal,deadline=A,Z,D
else:
    assert direction=='return'
    raw,may,deadline,engine=data
    start,goal=Z,A
    permit=raw==['P','J','59070c010201']

def emit(row):print(json.dumps(row),flush=True)
if permit:
    emit(['move',(start,goal)] if deadline>=1 else ['hold',None])
elif not may or not (choice:=select(start,goal,engine)) or choice[0]>deadline:
    emit(['hold',None])
elif not choice[1]:
    emit(['move',choice[-1]])
else:
    _,_,site,pos,p=choice
    emit(['inspect',p,site])
    here=json.loads(sys.stdin.readline())
    try:valid=support(pos,site,here)
    except ValueError:emit(['hold',None])
    else:
        tail=route(pos,goal,avoid(valid),engine)
        assert tail and len(p)+len(tail)-1<=deadline
        emit(['move',tail])
