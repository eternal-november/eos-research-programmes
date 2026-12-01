"""One declared local formation policy, no global actual pair."""
from fractions import Fraction as Q
import json,sys
role=sys.argv[1]
for line in sys.stdin:
    x=json.loads(line)
    if role=='left':
        assert len(x)==1 and x[0] in (0,1)
        answer=[bytes(x).hex(),'0']
    else:
        b,observed,t=x
        assert b in (0,1)
        s=Q(t)
        if observed is None or s>Q(3,2):
            answer=None
        else:
            q=bytes.fromhex(observed)
            assert q in (b'\x00',b'\x01')
            answer=['1' if q[0]==b else '-1',str(s)]
    print(json.dumps(answer),flush=True)
