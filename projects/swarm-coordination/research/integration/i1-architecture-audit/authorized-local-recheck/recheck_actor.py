"""Local extension: one authorized read when original disposition is absent."""
import json,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
role,src,kind=sys.argv[1:4]
key=bytes((int(src),12,1))
ask=b'Q'+key+bytes([2,1])
permit=bytes([3])+key+bytes([2,1])
note=grant=body=action=None
waiting=False

def hx(x):return bytes.fromhex(x) if x else None
def scope(x):return x is not None and len(x)==6 and x[1:4]==key
def terminal(x):return scope(x) and x[0]==1 and x[4]==0
def category(x):
    if terminal(x):return 'old'
    if scope(x) and x[0]==2 and x[4:]==bytes([2,1]):return 'live'
    return 'unknown'

def decide():
    global action,cur
    tag=category(note)
    if kind=='checked':
        from image import compile_image,episode
        img=compile_image()
        cur=episode.Cursor(img,img.digest)
        assert cur.action(0)=='read-local'
        cur.cross(1,(tag,grant==permit))
        action=cur.action(1)
    else:
        action='replay-receipt' if tag=='old' else 'apply-live' if tag=='live' and grant==permit else 'hold'
    return action

def rpc(row):
    global note,grant,body,waiting
    op,*vals=row
    if role=='witness':
        assert op=='source-reply'
        query,disposition=map(hx,vals)
        if query==ask and category(disposition)!='unknown':return disposition.hex()
        return None
    if op=='initial':
        assert action is None and not waiting
        note,grant=map(hx,vals)
        if category(note)=='unknown':
            # This power is pre-enrolled and read-only. The mode and
            # actual world are never present in the process arguments.
            waiting=True
            return ['qualified-read',ask.hex()]
        return [decide(),None]
    if op=='actual-read':
        assert waiting and action is None
        waiting=False
        note=hx(vals[0])
        return decide()
    if op=='writer-reply':
        assert action is not None
        exact=hx(vals[0])
        body=note if action=='replay-receipt' else exact if action=='apply-live' and terminal(exact) else None
        if kind=='checked':
            cur.cross(2,('settled' if body else 'pending',))
            assert cur.action(2)==('tell-route' if body else 'hold-route')
        return body.hex() if body else None
    assert op=='local-publication-status'
    return 'sent-without-route-confirmation' if body else 'pending-no-exact-result'

for line in sys.stdin:print(json.dumps(rpc(json.loads(line))),flush=True)
