"""Negative control: do not turn the traced shared gate into an oracle."""
import json,sys
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from itertools import pairwise
BASE=Path(sys.argv[1]).resolve(); HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(BASE),str(BASE/'held'),str(BASE/'foot/maze')]
from _while_partitioned import trial,radio_send
from world import edge,E,block,walls,R,panel
with TemporaryDirectory() as d:
    root=Path(d)
    def early(r,route):
        assert route('read')[0]==1
        notice=radio_send(r,'9.625','P','J','570c01040101')
        p=run([sys.executable,'-I',str(HERE/'route_local.py'),str(BASE),'checked'],
              cwd=root,input=json.dumps([['P','J',notice],4])+'\n',capture_output=True,text=True,check=True)
        path=tuple(map(tuple,json.loads(p.stdout)))
        assert path[-1]==(0,4)
        scene=walls+(panel(((0,2),(0,3))),)
        assert len(path)==5 and all(edge(a,b) in E and not block(a,b,scene,R) for a,b in pairwise(path))
        assert radio_send(r,'10.5','J','P','580c01040201')=='580c01040201'
        return 4
    result=trial(root,True,True,'success','separate','checked',
                 lambda r,route,done,kind:route('read'),early,spent_before_rejoin=True)
    assert result[0]==(True,True) and not result[1]
    assert result[-1]==4 and result[-2][0]==1
    booked=next(out for frame,out in result[5] if frame.startswith('10.625 J Far'))
    assert booked[2] is None
    print("motion and new report complete, but earlier required receipt is missing and shared hold remains")
