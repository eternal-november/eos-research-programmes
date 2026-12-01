"""A moving relay stays connected until held support can really depart."""
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
import sqlite3
from formation_visibility_route import (ANCHORS,START,GOAL,box,intersect,at,cuts,
                                          observed,shadow,safety,Radio)
OLD=(Q(-3),Q(0))
SPEED=8  # route parameter t/8, physical speed 1
GOOD=box(0),box(4)
HIDDEN=box(0),box(2)
DEPART=Q(21,8)
DEADLINE=Q(3)
NONCE=b'2'

def p(t):return at(START,GOAL,t/SPEED)

def leg(boxes,release=None):
    safety(START,GOAL,boxes)
    assert all(intersect(x,y,b) is None for x,y,b in product((OLD,),(ANCHORS[0],),boxes))
    assert all(sum((x-y)**2 for x,y in zip(OLD,q))<=12**2 for q in (START,GOAL))
    events={SPEED*t for t in cuts(START,GOAL,boxes,(*ANCHORS,OLD))}
    if release is not None:events.add(release)
    ordered=sorted(events)
    for t in sorted(events|{(l+r)/2 for l,r in zip(ordered,ordered[1:])}):
        z=p(t)
        if observed(z,boxes):continue
        if release is not None and t>=release:return False
        if not all(intersect(OLD,z,b) is None for b in boxes):return False
    return True

def blackouts(boxes):
    a,b=([s for o in boxes if (s:=shadow(START,GOAL,x,o)) is not None] for x in ANCHORS)
    return tuple(sorted((8*max(l,L),8*min(r,R))
                        for (l,r),(L,R) in product(a,b) if max(l,L)<=min(r,R)))

def direct(boxes,cut):
    holes=blackouts(boxes)
    older=[s for o in boxes if (s:=shadow(START,GOAL,OLD,o)) is not None]
    # If any old shadow touches a gap, all three can fail before release.
    return (all(not any(max(l,8*L)<=min(r,8*R) for L,R in older) for l,r in holes)
            and (cut is None or all(r<cut for l,r in holes)))

def native(boxes,candidate,mode):
    live=mode not in ('stale','missing')
    # In this fixture the local signed request is attempted 1/32 time unit
    # before cut, with both contemplated operational cuts dyadic.
    stamp=candidate-Q(1,32)
    candidates=observed(p(stamp),boxes)
    lastlink=bool(candidates)
    bridge=('A','B')[min(candidates)] if candidates else 'A'
    can=live and mode!='lost' and lastlink and leg(boxes,candidate)
    with TemporaryDirectory() as temp,sqlite3.connect(Path(temp)/'holds.db') as h:
        h.executescript("""
            create table auth(gen int, ready int, departed int);
            insert into auth values(2,0,0);
            create table owed(name text primary key, done int);
            insert into owed values('replacement-relay-work',0);
            insert into owed values('main-survey',0);
            create trigger mustqualify before update of departed on auth
            when new.departed and not old.ready
            begin select raise(abort,'support remains live');end;
        """)
        radio=Radio(5)
        try:
            data=b'1' if mode=='stale' else NONCE
            token=radio.send(str(float(stamp)),'P',bridge,data,not lastlink or mode=='missing')
            assert bool(token[2])==(lastlink and mode!='missing')
            evidence=radio.send(str(float(candidate)),bridge,'Side',data,
                                mode=='lost' or token[2] is None)
            if evidence[2]==str(h.execute('select gen from auth').fetchone()[0]).encode() and leg(boxes,candidate):
                h.execute('update auth set ready=1')
            try:h.execute('update auth set departed=1')
            except sqlite3.IntegrityError:assert not can
            else:
                assert can and candidate+Q(1,4)<=DEADLINE
                old=radio.send(str(float(candidate+Q(1,4))),'Side','Surface2',b'D')
                assert old[0:3]==(1,1,b'D')
                h.execute("update owed set done=1 where name='replacement-relay-work'")
            assert leg(boxes,candidate if can else None)
            new=radio.send('8.25','P','A',b'M')
            assert new[0:3]==(1,1,b'M')
            onward=radio.send('8.75','A','Surface2',b'M')
            assert onward[0:3]==(1,1,b'M')
            h.execute("update owed set done=1 where name='main-survey'")
            return can,tuple(h.execute('select done from owed order by name'))
        finally:radio.close()

def main():
    assert blackouts(GOOD)==()
    assert blackouts(HIDDEN)==((Q(10,7),Q(18,7)),)
    for boxes in (GOOD,HIDDEN):
        for r in (None,Q(5,2),Q(18,7),DEPART):
            assert leg(boxes,r)==direct(boxes,r)
    assert not leg(HIDDEN,Q(18,7)) # closed obstruction at contact
    assert leg(HIDDEN,DEPART)
    for boxes,cut,mode in product((GOOD,HIDDEN),(Q(5,2),DEPART),('current','stale','lost','missing')):
        ok,ledger=native(boxes,cut,mode)
        assert ok==(mode=='current' and (boxes==GOOD or cut==DEPART))
        assert ledger==((1,),(int(ok),))
    print('native release: held support covers the adverse closed pit [10/7,18/7]; release at 18/7 fails')
    print('16 joined runs: later real receipt settles both; missing, stale or too-early release retains old support')
    print('direct closed-shadow reference agrees; no arbitrary forced support loss is assumed recoverable')
if __name__=='__main__':main()
