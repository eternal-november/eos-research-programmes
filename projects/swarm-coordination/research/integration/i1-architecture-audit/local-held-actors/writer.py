"""The actual effect writer, not a policy with peer observations."""
import json,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from machine import Cave,Brake,Resource,Frame,OLD,NEW
primitive={'7':Cave,'9':Brake}[sys.argv[1]]()
m=Resource(Path('effect'),primitive)
def pack(f):return f.wire().hex() if f else None
def unpack(x):return Frame.from_wire(bytes.fromhex(x)) if x else None
def at_port(request):
    op,*args=request
    if op=='initial-effect':return pack(m.issue(40,OLD))
    if op=='old-fenced':return pack(m.issue(61,OLD))
    if op=='allocate':return pack(m.transfer())
    if op=='live-permission':return m.recognize(args[0])
    if op=='commit':
        return pack(m.issue(78,NEW,*map(unpack,args)))
    assert op=='audit'
    phy,effects=m.read()
    return phy,[[a,b,c.hex(),d] for a,b,c,d in effects]
for line in sys.stdin:
    print(json.dumps(at_port(json.loads(line)),separators=(',',':')),flush=True)
