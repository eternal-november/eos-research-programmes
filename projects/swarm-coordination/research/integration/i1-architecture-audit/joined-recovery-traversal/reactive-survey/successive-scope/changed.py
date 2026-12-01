"""Two disclosed effect-tape directions on a different pinned collision source."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
from successive import replay
card=json.loads(Path(__file__).with_name('public-changed.json').read_text())
for f,s in [(0,1),(1,0)]:
    results=[]
    for arm in ('checked','direct','actual-cops'):
        with TemporaryDirectory() as d:
            x=replay(Path(d),card,(True,False,'success',f,s,'fresh',True),arm)
            assert x[0]==(True,True) and x[1] and x[-1][0] and x[-2][2]=='580c01040201'
            results.append(x)
    assert results[0]==results[1] and results[0][:7]==results[2][:7]
    expected=((1,(6,6)),(2,(6,5)),(4,(5,5) if s else (6,4)),(5,(5,4)),(6,(5,3)))
    assert results[0][-1][1]==expected
    print(f,s,results[0][-1][1])
