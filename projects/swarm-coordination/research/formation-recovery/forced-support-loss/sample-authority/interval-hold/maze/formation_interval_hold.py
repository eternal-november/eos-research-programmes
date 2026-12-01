"""A real current bridge is not its own continuing reservation."""
from contextlib import ExitStack
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import formation_forced_support as f
from formation_sample_authority import role,RETRY_GATE,DEADLINE,SLOT

READY=Q(15,8)
HANDOFF=RETRY_GATE
DT=READY-HANDOFF
L,R=f.blackouts(f.HIDDEN)[0]
L,R=L+DT,R+DT
SHORT,LONG=Q(3),Q(49,16)
PHYSICAL=Q(3,2)
SIDE=Q(1,16)

def timecheck(end):
    if end is None:return False
    return end>R and Q(8)+DT+f.BYTE_DELAY<=DEADLINE

def shadows(p,crash,end):
    # Independent finite history partition, considering all closed changes.
    events={Q(0),HANDOFF,READY,crash,Q(8)+DT}
    if end:events.add(end)
    for u in f.cuts(f.START,f.GOAL,f.HIDDEN,(*f.ANCHORS,f.OLD,f.SPARE)):
        d=8*u;events.add(d if d<HANDOFF else d+DT)
    q=sorted(t for t in events if 0<=t<=Q(8)+DT)
    for t in set(q)|{(x+y)/2 for x,y in zip(q,q[1:])}:
        d=t if t<=HANDOFF else HANDOFF if t<=READY else t-DT
        p=f.pos(d)
        if f.observed(p,f.HIDDEN):continue
        if t<crash and f.qualified(f.OLD,p):continue
        if end and READY<=t<end and f.qualified(f.SPARE,p):continue
        return False
    return True

def exercise(which,requested,side_due,notice,crash):
    with TemporaryDirectory() as temp,ExitStack() as x:
        p=Path(temp)
        H=x.enter_context(role(p/'host','host'));S=x.enter_context(role(p/'spare','spare'))
        J=x.enter_context(role(p/'surveyor','surveyor'))
        r=f.Radio(5);x.callback(r.close)
        def w(t,u,v,msg,lost=False):
            if msg is None:return None
            rec=r.send(str(float(t)),u,v,bytes.fromhex(msg),lost)[2]
            return rec.hex() if rec is not None else None
        actual=w(Q(1,2),'Surface2','B','4402')
        gotten=w(SLOT,'B','Surface2',H('sample','Surface2',actual))
        assert S('depart',str(SLOT),'B',gotten)
        assert w(Q(3,4),'Side','A','5a')=='5a'
        assert S('dock',str(SLOT+1))=='5202'
        lease=S('lease',str(READY),str(requested),str(side_due))
        if lease is not None:assert requested+SIDE<=side_due
        got=w(READY,'Surface2','P',lease if notice!='stale' or lease is None else ('5201'+lease[4:]),notice=='lost')
        local=J('lease',str(READY),'Surface2',got)
        authenticated=Q(local) if local is not None else None
        # Both policies see only the currently committed received interval,
        # never the private crash time or the spare's unreceived state.
        run= timecheck(authenticated) if which=='checked' else (
            authenticated is not None and shadows(None,PHYSICAL,authenticated)
            and Q(8)+DT+f.BYTE_DELAY<=DEADLINE)
        side=S('side',str(SHORT),str(side_due))
        if side is None:
            assert lease is not None and requested==LONG and requested+SIDE<=side_due
            side=S('side',str(LONG),str(side_due))
            sidet=LONG+SIDE
        else:sidet=SHORT+SIDE
        assert w(sidet,'Surface2','A',side)=='5302'
        if run:
            assert shadows(None,crash,requested)
            assert H('survey','P',w(Q(8)+DT+f.BYTE_DELAY,'P','B','4d02'))
        else:
            assert all(f.visibility(f.START,f.pos(HANDOFF),f.HIDDEN))
        return run,sidet,H('audit'),S('audit'),J('audit'),r.tape

if __name__=='__main__':
    f.plant_geometry()
    assert READY<L<SHORT<=R<LONG<DEADLINE
    assert not shadows(None,PHYSICAL,R) and shadows(None,PHYSICAL,LONG)
    # Any stop coordinate under this same first-order law: at READY
    # progress cannot exceed 10/7 in the early crash history.
    assert READY+(f.blackouts(f.HIDDEN)[0][1]-f.blackouts(f.HIDDEN)[0][0])==Q(169,56)>SHORT
    n=passed=0
    for h,d,m,c in product((SHORT,LONG),(Q(49,16),Q(25,8)),('current','lost','stale'),(PHYSICAL,Q(2))):
        a=exercise('checked',h,d,m,c);b=exercise('direct',h,d,m,c)
        assert a==b and a[0]==(h==LONG and d==Q(25,8) and m=='current')
        assert a[1]<=d
        n+=1;passed+=a[0]
    print(n,passed)
    print('actual partial lease at cut 3 expires during the survey overlap')
    print('at 49/16, both duties are feasible only when the separately booked sample can finish at 25/8')
    print('closed end and lost/stale receipt deny the short survey; all older and unaffiliated work survives')
