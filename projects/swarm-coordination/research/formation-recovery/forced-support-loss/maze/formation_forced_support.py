"""Joined R6 mount: an unexpected support loss vs an authorized planned departure."""
from fractions import Fraction as Q
from itertools import product
from tempfile import TemporaryDirectory
from pathlib import Path
import sqlite3
from formation_visibility_route import (ANCHORS,START,GOAL,Radio,box,at,cuts,route,length,
    stroke,observed,intersect,profile,direct,visibility,R,RANGE)
from formation_retained_overlap import OLD,HIDDEN,blackouts

SPARE=(-Q(4),Q(0))
START_SPARE=(-Q(5),Q(0))
GATE=Q(5,4)
EXCURSION=Q(1)
BYTE_DELAY=Q(1,4)
PLANNED_BREAK=Q(21,8)
SAMPLE=Q(1,2)
DEADLINES=(Q(17,2),Q(35,4),Q(57,4))

def pos(d):
    return at(START,GOAL,d/8)

def qualified(anchor,p):
    return sum((x-y)**2 for x,y in zip(anchor,p))<=RANGE**2 and all(
        intersect(anchor,p,b) is None for b in HIDDEN)

def plant_geometry():
    assert stroke(START_SPARE,SPARE)==EXCURSION
    assert all(Q(2)*R < abs(p[0]-OLD[0]) for p in (START_SPARE,SPARE))
    assert all(intersect(START_SPARE,SPARE,b,R) is None for b in HIDDEN)
    assert all(qualified(SPARE,a) for a in ANCHORS)
    assert qualified(OLD,ANCHORS[0])
    for s in (START,GOAL):
        # Entire direct leg lies at y=4, four body radii from the stopped support.
        assert (s[1]-OLD[1])>Q(2)*R
        assert sum((x-y)**2 for x,y in zip(SPARE,s))<=RANGE**2
    l,r=blackouts(HIDDEN)[0]
    events={t*8 for t in cuts(START,GOAL,HIDDEN,(SPARE,)) if l<=8*t<=r}|{l,r}
    samples=events|{(a+b)/2 for a,b in zip(sorted(events),sorted(events)[1:])}
    assert all(qualified(SPARE,pos(t)) for t in samples)
    assert GATE<blackouts(HIDDEN)[0][0] and observed(pos(GATE),HIDDEN)
    assert profile(route(7),HIDDEN)[0] and direct(route(7),HIDDEN)

def planned(deadline):
    return 'kept-short' if Q(8)+BYTE_DELAY<=deadline else 'hold'

def select(deadline,awake):
    # The *contract* announces fixed eligibility, not the actual receipt or crash.
    can_short=awake and max(SAMPLE+EXCURSION+BYTE_DELAY-GATE,0)+8+BYTE_DELAY<=deadline
    if can_short:return 'gated-short'
    return 'detour' if length(route(7))+BYTE_DELAY<=deadline else 'hold'

def reference(deadline,awake):
    menu=[(length(route(h))+BYTE_DELAY,'detour') for h in (5,6,7)
          if length(route(h))+BYTE_DELAY<=deadline and direct(route(h),HIDDEN)]
    if awake:
        for n in range(60):
            start=GATE+Q(n,4)
            t=start-GATE+length(route(4))+BYTE_DELAY
            if t<=deadline and start>=SAMPLE+EXCURSION+BYTE_DELAY:
                menu.append((t,'gated-short'))
    return min(menu,default=(0,'hold'))[1]

def continuous(mode,break_at,depart,available):
    # Exact event partition after the mandatory hold point. No outage is
    # rounded away; OLD is dead from break_at, SPARE starts at available.
    if mode in ('hold','pending'):
        return all(visibility(START,pos(GATE),HIDDEN))
    if mode=='detour':
        return profile(route(7),HIDDEN)[0]
    dt=depart-GATE
    times={Q(0),GATE,depart,Q(8)+dt,break_at}
    if available is not None:times.add(available)
    for u in cuts(START,GOAL,HIDDEN,(*ANCHORS,OLD,SPARE)):
        s=8*u
        times.add(s if s<GATE else s+dt)
    tlist=sorted(t for t in times if 0<=t<=8+dt)
    def parameter(t):
        return t if t<=GATE else GATE if t<=depart else t-dt
    for t in set(tlist)|{(a+b)/2 for a,b in zip(tlist,tlist[1:])}:
        p=pos(parameter(t))
        if observed(p,HIDDEN):continue
        if t<break_at and qualified(OLD,p):continue
        if available is not None and available<=t and qualified(SPARE,p):continue
        return False
    return True

def independent(mode,break_at,depart,available):
    l,r=blackouts(HIDDEN)[0]
    if mode in ('hold','pending'):return GATE<l
    if mode=='detour':return direct(route(7),HIDDEN)
    l+=depart-GATE;r+=depart-GATE
    u=max(break_at,l)
    return u>r or (available is not None and available<=u)

def execute(rule,deadline,retained,reserve,fault,receipt):
    # The environment's support-loss time is read only by the assessor.
    # A planned retained-support regime actually holds through the closed shadow.
    choice=planned(deadline) if retained else rule(deadline,reserve)
    assert choice in ('hold','gated-short','kept-short','detour')
    with TemporaryDirectory() as temp,sqlite3.connect(Path(temp)/'service.db') as c:
        c.executescript("""
        create table obligations (k text primary key, done int not null);
        insert into obligations values('sample',0),('survey',0);
        create table spare (ready int check(ready in (0,1)));
        insert into spare values(0);
        """)
        radio=Radio(5)
        try:
            sample=radio.send('0.5','Surface2','B',b'D')
            assert sample[:3]==(1,1,b'D')
            c.execute("update obligations set done=1 where k='sample'")
            available=None
            if reserve:
                # Earliest certified movement: the spare is not allowed to
                # leave sampling before this actual required measurement.
                arrive=SAMPLE+stroke(START_SPARE,SPARE)
                assert arrive==Q(3,2)
                t=arrive+BYTE_DELAY
                deposited=radio.send(str(float(t)),'Surface2','P',b'2' if receipt!='stale' else b'1',
                                     receipt=='lost')
                if deposited[2]==b'2':
                    c.execute('update spare set ready=1')
                    available=t
            if choice=='gated-short' and c.execute('select ready from spare').fetchone()==(0,):
                choice='pending'
            depart=available if choice=='gated-short' else GATE
            assert depart is not None
            assert continuous(choice,fault,depart,available)
            assert independent(choice,fault,depart,available)
            end=None
            if choice not in ('hold','pending'):
                end=(length(route(7)) if choice=='detour' else 8+depart-GATE)+BYTE_DELAY
                assert end<=deadline
                finish=radio.send(str(float(end)),'P','Surface2',b'M')
                assert finish[:3]==(1,1,b'M')
                c.execute("update obligations set done=1 where k='survey'")
            return choice,end,tuple(n for _,n in c.execute('select * from obligations order by k')),tuple(radio.tape)
        finally:radio.close()

def eventual_only():
    """A comparator may actually reconnect without ever satisfying continuity."""
    failed=Q(3,2)
    cut=Q(21,8)  # The first tested confirmation strictly beyond the closed hole.
    assert not continuous('kept-short',failed,GATE,None)
    assert not observed(pos(Q(13,8)),HIDDEN) and observed(pos(cut),HIDDEN)
    radio=Radio(5)
    try:
        assert radio.send('0.5','Surface2','B',b'D')[:3]==(1,1,b'D')
        lost=radio.send('1.625','P','A',b'H',True)
        assert lost[:3]==(1,0,None)
        assert radio.send('2.625','P','A',b'H')[:3]==(1,1,b'H')
        assert radio.send('8.25','P','Surface2',b'M')[:3]==(1,1,b'M')
    finally:radio.close()
    return cut

def main():
    plant_geometry()
    assert blackouts(HIDDEN)==((Q(10,7),Q(18,7)),)
    earliest=Q(3,2)
    assert not continuous('kept-short',earliest,GATE,None)
    assert not independent('kept-short',earliest,GATE,None)
    assert continuous('kept-short',PLANNED_BREAK,GATE,None)
    # Independent physical truth check includes the closed end of the blackout.
    assert not continuous('kept-short',Q(18,7),GATE,None)
    assert continuous('kept-short',PLANNED_BREAK,GATE,None)
    # Even with an unrestricted stopping position along this rail and no
    # prescribed gate, in the early crash history one cannot cover the
    # interval before it starts. The best possible time at or before its
    # start is enough to exclude the 8.5 service goal under continuity.
    l,u=blackouts(HIDDEN)[0]
    certified=SAMPLE+EXCURSION+BYTE_DELAY
    assert l<earliest<u and certified>earliest
    assert certified+8-l+BYTE_DELAY==Q(60,7)>DEADLINES[0]
    assert eventual_only()==PLANNED_BREAK
    n=full=pending=0
    for d,retained,reserve,receipt in product(DEADLINES,(False,True),(False,True),('live','stale','lost')):
        for crash in (PLANNED_BREAK,) if retained else (Q(3,2),Q(2),Q(18,7)):
            a=execute(select,d,retained,reserve,crash,receipt)
            b=execute(reference,d,retained,reserve,crash,receipt)
            assert a==b
            assert a[2]==(1,int(a[1] is not None))
            n+=1;full+=a[1] is not None;pending+=a[0]=='pending'
    print(n,full,pending)
    print('planned cut 21/8 preserves 33/4; uncontrolled support loss admits gated 35/4 only with current reserve')
    print('the 17/2 deadline is impossible on the short rail even with arbitrary stopping; earliest lower bound 60/7')
    print('eventual reconnection at 21/8 and timely survey do not certify continuous connectivity')
    print('the older measurement always settles; no confirmed replacement leaves the guarded short path pending')
if __name__=='__main__':main()
