"""Separately owned optical and receiver commitments on one native run."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3
from formation_retained_overlap import HIDDEN,p,leg,direct,observed,Radio

EARLY,MID,LATE=Q(3,2),Q(15,8),Q(9,4)
CUTS=Q(5,2),Q(21,8),Q(11,4)
DUTY=Q(3)
GUARD=Q(1,32)

def optical(r):
    return bool(observed(p(r-GUARD),HIDDEN)) and leg(HIDDEN,r) and r+Q(1,4)<=DUTY

def fits(q,r):
    return r+Q(1,4)-q>1

def select(offer):
    return min(((q,r) for q,r in product(offer,CUTS) if optical(r) and fits(q,r)),default=None)

def reference(offer):
    # Exact Cartesian direct, with independent angular-shadow implementation
    # and the receiver accounting both old packets against the same receive.
    answers=[]
    for r,q in product(CUTS,offer):
        if not observed(p(r-GUARD),HIDDEN) or not direct(HIDDEN,r):continue
        earlier_in_window=q>=r+Q(1,4)-1
        if (4+2*earlier_in_window)<=5 and (r+Q(1,4)<=3):answers.append((q,r))
    return min(answers,default=None)

def time(t):return str(float(t))

def run(offer,mode):
    assert select(offer)==reference(offer)
    chosen=select(offer) if mode!='local-only' else (max(offer),min(r for r in CUTS if optical(r)))
    q,r=chosen if chosen else (min(offer),min(r for r in CUTS if optical(r)))
    if mode=='rebind':
        assert offer==(EARLY,LATE)
        q=LATE   # The independent source changes its actual installed slot before reporting.
    with TemporaryDirectory() as d,sqlite3.connect(Path(d)/'prior.db') as prior,sqlite3.connect(Path(d)/'support.db') as onward:
        prior.executescript("""create table report(gen int, arrived real, size int, owed int);
           insert into report values(2,null,2,1);
           create table allowed(cut real primary key);""")
        actual_offer=(LATE,) if mode=='rebind' else offer
        prior.executemany('insert into allowed values (?)',((float(x),) for x in actual_offer))
        if mode=='rebind':prior.execute('update report set gen=3')
        onward.executescript("""create table relay(support int, admit int, dependent int, survey int);
          insert into relay values(1,0,1,1);
          create trigger held before update of support on relay when not old.admit
          begin select raise(abort,'live old support');end;""")
        radio=Radio(5)
        try:
            assert prior.execute('select cut from allowed where cut=?',(float(q),)).fetchone()
            arrived=radio.send(time(q),'C','Surface2',b'PP')
            assert arrived[0:3]==(1,1,b'PP')
            prior.execute('update report set arrived=?,owed=0',(float(q),))
            # The receiver commits the prior report independently; recovery
            # only learns its actual time from this stamped fixture notice.
            # Wire payload is one symbol for this finite agreed slot menu.
            wire={EARLY:b'E',MID:b'M',LATE:b'L'}
            stamp=radio.send(time(q+Q(1,16)),'Surface2','Side',wire[q],mode=='notice-lost')
            known=next((k for k,v in wire.items() if v==stamp[2]),None)
            g=observed(p(r-GUARD),HIDDEN)
            assert g
            bridge=('A','B')[min(g)]
            assert radio.send(time(r-GUARD),'P',bridge,b'2')[2]==b'2'
            effect=radio.send(time(r),bridge,'Side',b'2')
            assert effect[2]==b'2'
            admit=optical(r) and (mode=='local-only' or
                                  (chosen is not None and known is not None and fits(known,r)))
            if admit:
                onward.execute('update relay set admit=1')
                onward.execute('update relay set support=0')
                dsend=radio.send(time(r+Q(1,4)),'Side','Surface2',b'DUTY')
                # A legal departure is not a service receipt.
                assert (dsend[2]==b'DUTY')==fits(q,r)
                if dsend[2]==b'DUTY':
                    onward.execute('update relay set dependent=0')
            else:
                try:onward.execute('update relay set support=0')
                except sqlite3.IntegrityError:pass
                else:raise AssertionError('release bypassed scoped joint guard')
            assert leg(HIDDEN,r if admit else None)
            assert radio.send('8.25','P','A',b'S')[2]==b'S'
            assert radio.send('8.75','A','Surface2',b'S')[2]==b'S'
            onward.execute('update relay set survey=0')
            assert prior.execute('select owed from report').fetchone()==(0,)
            return onward.execute('select support,dependent,survey from relay').fetchone()
        finally:radio.close()

def main():
    assert not fits(MID,Q(21,8)) # equality is still in the rolling window
    assert select((MID,))==(MID,Q(11,4))
    assert select((EARLY,LATE))==(EARLY,Q(21,8))
    assert select((LATE,)) is None
    for offer,mode in product(((EARLY,LATE),(MID,),(LATE,)),('joint','notice-lost','local-only')):
        s=run(offer,mode)
        if mode=='local-only':assert s==(0,1,0)
        elif mode=='notice-lost' or offer==(LATE,):assert s==(1,1,0)
        else:assert s==(0,0,0)
    assert run((EARLY,LATE),'rebind')==(1,1,0)
    print('two independently valid local receipts can lose the older 4-byte report on the same native execution')
    print('early actual delivery or later earned release restores joint service; equality is not a free window')
    print('10 joined cases: late rebind, unavailable receipt or genuine incompatibility retains support, main survey still settles')
if __name__=='__main__':main()
