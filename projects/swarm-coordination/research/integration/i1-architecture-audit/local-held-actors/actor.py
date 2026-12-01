"""Local role state machine. There is no occupied world's handle here."""
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
role,src,kind=sys.argv[1:4]
key=bytes((int(src),12,1))
expected=b'\x03'+key+b'\x02\x01'
body=None
action=None
history=None
if role=='new' and kind=='checked':
    from image import compile_image,episode
    img=compile_image()
    cur=episode.Cursor(img,img.digest)
    assert cur.action(0)=='read-local'

def hexbyte(x):return bytes.fromhex(x) if x else b''
def scoped(x):return len(x)==6 and x[1:4]==key
def terminal(x):return scoped(x) and x[:1]==b'\x01' and x[4]==0
def sent(x):return x.hex() if x else None

def at_port(req):
    global body,action,history
    op,*args=req
    if role=='old':
        assert op=='locally-observed'
        note=hexbyte(args[0])
        offer=scoped(note) and note[:1]==b'\x02' and note[4:]==b'\x02\x01'
        return sent(note) if offer or terminal(note) else None
    if role=='route':
        assert op=='peer-receipt'
        # Endpoint and direction are part of the trusted fixture interface.
        return 'release' if terminal(hexbyte(args[0])) else 'hold'
    assert role=='new'
    if op=='decide':
        assert action is None
        note,grant=map(hexbyte,args)
        if terminal(note):tag='old'
        elif scoped(note) and note[:1]==b'\x02' and note[4:]==b'\x02\x01':tag='live'
        else:tag='unknown'
        has_grant=grant==expected
        if kind=='checked':
            cur.cross(1,(tag,has_grant))
            action=cur.action(1)
        else:
            action={'old':'replay-receipt','live':'apply-live' if has_grant else 'hold','unknown':'hold'}[tag]
        history=note if action=='replay-receipt' else None
        return action
    if op=='writer-reply':
        assert action is not None
        exact=hexbyte(args[0])
        body=history if action=='replay-receipt' else exact if action=='apply-live' and terminal(exact) else None
        if kind=='checked':
            cur.cross(2,('settled' if body else 'pending',))
            assert cur.action(2)==('tell-route' if body else 'hold-route')
        return sent(body)
    if op=='local-publication-status':
        assert not args
        return 'sent-without-route-confirmation' if body else 'pending-no-exact-result'
    raise AssertionError(op)

for line in sys.stdin:
    print(json.dumps(at_port(json.loads(line)),separators=(',',':')),flush=True)
