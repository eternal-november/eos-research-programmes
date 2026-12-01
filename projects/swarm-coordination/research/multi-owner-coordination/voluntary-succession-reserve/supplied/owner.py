"""Closed source roles for civil simulation; all amounts are model credits."""
import json,sys
from pathlib import Path
base=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(base/'held'))
from machine import Brake,Cave,Resource,Frame,OLD,NEW
source=int(sys.argv[2])
ROLE=sys.argv[3]
m=Resource(Path('physical.sqlite'),Cave() if source==7 else Brake())
# Kind 4 records exact retirement in this new model. Keeping command/effect
# recognition in the same SQLite authority is what prevents a later exercise.
def disposition(seal):
    with m.tx() as c:
        holder,epoch,can_apply,prepared,exact=c.execute('select * from claim').fetchone()
        if exact is not None:return bytes(exact).hex()
        if not seal and holder!=0:
            return Frame(5,*m.key,holder,epoch).wire().hex()  # current empty; not final
        c.execute('update claim set holder=0,epoch=1,can_apply=0,proposed=null')
        return Frame(4,*m.key,OLD,1).wire().hex()
def call(req):
    op,*args=req
    if op in ('effect','licensed-effect'):
        if ROLE=='entrant' and (op!='licensed-effect' or args!=['J','B','56090c010104']):
            return None
        if ROLE!='entrant' and op!='effect':
            return None
        r=m.issue(40,OLD)
        return r.wire().hex() if r is not None else None
    if op=='current':return disposition(False)
    if op=='seal':return disposition(True)
    if op=='audit':
        physical,records=m.read()
        return [physical,[(t,who,bytes(r).hex(),h) for t,who,r,h in records]]
    raise ValueError('source operation')
for line in sys.stdin:print(json.dumps(call(json.loads(line))),flush=True)
