"""Same-history effect-local admission for the pinned SQLite actuator."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/'source'))
from catalogue import Catalogue, Context
from native import CAP, menu, start, transitions
from plant import get

# This single mechanical extraction lets the original effect body run under
# the transaction opened by admission. Authorization and writes are unchanged.
import plant
def original_effect_body():
    s=Path(plant.__file__).read_text()
    old="    db.execute('begin immediate')\n    p,f,g,t,k,scope=get(db)"
    new="    assert db.in_transaction\n    p,f,g,t,k,scope=get(db)"
    assert s.count(old)==1
    ns={'__name__':'instrumented_plant'}
    exec(compile(s.replace(old,new),plant.__file__,'exec'),ns)
    return ns['apply']
effect=original_effect_body()

def select_and_apply(db, deadline, expected_slot=1, interleave=None):
    # Trust boundary: writer-local effect state and its current generation.
    # An external party may request the duty, not supply the successor mask.
    db.execute('begin immediate')
    try:
        p,f,g,slot,gen,scope=get(db)
        old=db.execute('select slot,gen,a,erased from effects order by slot').fetchall()
        if interleave is not None: interleave()
        if slot!=expected_slot:
            return ('stale_cut',None)
        if gen!=2 or scope not in (1,2):
            return ('unbound_source',None)
        if len(old)!=1 or old[0][:3]!=(0,1,1):
            return ('unbound_source',None)
        s=next(x for x in start(bool(old[0][3])) if x.grip==scope)
        s,=transitions(s,1,'declared')
        if (s.phase,s.speeds)!=(slot+1,(p,f,g)):
            return ('unbound_source',None)
        c=Catalogue(Context('pinned-964','timely','declared',deadline))
        choices=c.joined(frozenset({s}))
        if not choices:
            return ('no_joint_policy',None)
        policy=dict(min((tuple(sorted(row)) for row in choices),key=repr))
        a=policy[()]
        assert a in menu(s.phase) and abs(g)<=CAP
        out=effect(db,slot,gen,a,0,'direct')
        assert out!=['denied']
        return ('admitted',(gen,a,out,policy))
    finally:
        if db.in_transaction: db.rollback()
