"""Two owners, one retained timing bound, and no exact accepted-time read."""
from dataclasses import dataclass
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
import sqlite3
from formation_custody_join import EARLY,MID,LATE,CUTS,GUARD,HIDDEN,p,leg,observed,Radio

TIGHT,WIDE=Q(23,8),Q(3)
FULL=(EARLY,MID)
WIDENED=(EARLY,MID,LATE)
TICK=32

def tap(t):return str(float(t))

@dataclass(frozen=True)
class EffectBound:
    name:str
    generation:int
    accepted_by:Q

def open_receiver(db):
    db.executescript("""
      create table authority(gen int, held int, noninterference int);
      insert into authority values(2,0,1);
      create table slot(gen int, ticks int);
      create table actual(ticks int, count int);
      create trigger pin_authority before update of gen on authority
      when old.held begin select raise(abort,'receiver envelope held');end;
      create trigger pin_slot before insert on slot
      when (select held from authority) begin select raise(abort,'receiver envelope held');end;
      create trigger pin_delete before delete on slot
      when (select held from authority) begin select raise(abort,'receiver envelope held');end;
      create trigger pin_update before update on slot
      when (select held from authority) begin select raise(abort,'receiver envelope held');end;
    """)
    db.executemany('insert into slot values(2,?)',((int(x*TICK),) for x in FULL))
    db.commit()

def export(db):
    g,=db.execute('select gen from authority').fetchone()
    b,=db.execute('select max(ticks) from slot where gen=?',(g,)).fetchone()
    return EffectBound('surface-2',g,Q(b,TICK))

def freeze(db,cert):
    db.execute('begin immediate')
    try:
        current,_,active=db.execute('select gen,held,noninterference from authority').fetchone()
        if not active or current!=cert.generation or cert!=export(db):return False
        db.execute('update authority set held=1')
        return True
    finally:db.commit()

def widen(db):
    with db:
        db.execute('update authority set gen=3')
        db.executemany('insert into slot values(3,?)',((int(x*TICK),) for x in WIDENED))

def source_issues(db,q,radio):
    gen,held,_=db.execute('select gen,held,noninterference from authority').fetchone()
    assert db.execute('select ticks from slot where gen=? and ticks=?',(gen,int(q*TICK))).fetchone()
    assert radio.send(tap(q),'C','Surface2',b'PP')[2]==b'PP'
    db.execute('insert into actual values (?,2)',(int(q*TICK),))
    if held:
        try:db.execute('update authority set gen=99')
        except sqlite3.IntegrityError:pass
        else:raise AssertionError("snapshot invalidation crossed its hold")
    db.commit()

def covered(b,r,deadline):
    return (r+Q(1,4)<=deadline and b<r-Q(3,4) and leg(HIDDEN,r)
            and bool(observed(p(r-GUARD),HIDDEN)))

def plan(b,deadline):
    return next((r for r in CUTS if covered(b,r,deadline)),None)

def exact(support,deadline):
    from formation_retained_overlap import direct
    # Uniform policy sees no actual q. Enumerate all released candidates
    # and all admitted physical arrival histories under the same capability.
    return next((r for r in CUTS if direct(HIDDEN,r) and observed(p(r-GUARD),HIDDEN)
                 and r+Q(1,4)<=deadline
                 and all(4+(2 if q>=r-Q(3,4) else 0)<=5 for q in support)),None)

def episode(mode,q,deadline,notice,protocol=None,frame_lost=False):
    with TemporaryDirectory() as temp,sqlite3.connect(Path(temp)/'receiver.db') as rc,sqlite3.connect(Path(temp)/'holder.db') as holder:
        open_receiver(rc)
        record=export(rc) # actual quanta captured before the actual q is chosen
        if mode in ('stale','widened'):widen(rc)
        if mode=='widened':record=export(rc)
        valid=freeze(rc,record)
        assert valid==(mode!='stale')
        support=WIDENED if mode in ('stale','widened') else FULL
        assert plan(max(support),deadline)==exact(support,deadline)
        radio=Radio(5)
        holder.executescript("""create table status(active int, prior_receipt_known int, duty int, survey int);
          insert into status values(1,0,1,1);""")
        try:
            received=None
            if protocol is not None:
                framed=protocol.pack(record)
                assert len(framed)==1
                received=radio.send('.5','Surface2','Side',framed,frame_lost)[2]
            source_issues(rc,q,radio)
            sy={EARLY:b'E',MID:b'M',LATE:b'L'}
            observation=radio.send(tap(q+Q(1,16)),'Surface2','Side',sy[q],not notice)[2]
            exact_q=next((k for k,v in sy.items() if v==observation),None)
            assert (exact_q==q) if notice else exact_q is None
            with holder:
                holder.execute('update status set prior_receipt_known=?',(int(exact_q is not None),))
            # A lost notice is not a lost committed scope. Stale pre-binding
            # is not valid; a distinct new true callback may qualify one row.
            b=exact_q if exact_q is not None else record.accepted_by if valid else None
            if protocol is None:
                r=plan(b,deadline) if b is not None else None
            else:
                r=protocol.choose(received if valid else None,record.generation,exact_q,deadline)
            slot=r if r is not None else CUTS[-1]
            members=observed(p(slot-GUARD),HIDDEN)
            bridge=('A','B')[min(members)]
            assert radio.send(tap(slot-GUARD),'P',bridge,b'2')[2]==b'2'
            assert radio.send(tap(slot),bridge,'Side',b'2')[2]==b'2'
            if r is not None:
                # The expected payoff is separately verified by source receive.
                assert leg(HIDDEN,r)
                assert radio.send(tap(r+Q(1,4)),'Side','Surface2',b'DUTY')[2]==b'DUTY'
                with holder:holder.execute('update status set active=0,duty=0')
            else:assert leg(HIDDEN,None)
            assert radio.send('8.25','P','A',b'S')[2]==b'S'
            assert radio.send('8.75','A','Surface2',b'S')[2]==b'S'
            with holder:holder.execute('update status set survey=0')
            assert rc.execute('select ticks,count from actual').fetchall()==[(int(q*TICK),2)]
            assert holder.execute('select active,duty,survey from status').fetchone()==((0,0,0) if r is not None else (1,1,0))
            return (r,tuple(radio.tape)) if protocol is not None else r
        finally:radio.close()

def main():
    count=0
    for mode,deadline,notice in product(('current','stale','widened'),(TIGHT,WIDE),(0,1)):
        for q in FULL if mode=='current' else WIDENED:
            r=episode(mode,q,deadline,notice)
            expected=exact((q,),deadline) if notice else exact(FULL if mode=='current' else WIDENED,deadline)
            assert r==expected,(mode,deadline,notice,q,r,expected)
            count+=1
    assert episode('current',EARLY,WIDE,0)==Q(11,4)
    assert episode('current',EARLY,WIDE,1)==Q(21,8)
    assert episode('current',EARLY,TIGHT,0) is None
    assert episode('current',EARLY,TIGHT,1)==Q(21,8)
    assert episode('stale',LATE,WIDE,0) is None
    print(count,'native scope/notice histories; stable finite envelope needs no exact arrival notice')
    print('uniform release 11/4 vs informed early 21/8; tight duty needs the early actual notice')
    print('true late widening does not inherit old bound; no release and survey still settles')
if __name__=='__main__':main()
