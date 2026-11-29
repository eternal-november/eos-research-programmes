"""Matched occurrence/absence at a deliberately masked remote source cut."""
from collections import Counter
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import sys

fixture=Path(sys.argv[1]).resolve()
sys.argv[1]=str(fixture/'source')
sys.path.insert(0,str(fixture))
import run as native
from delivery import query
from stack import Duty, Outcome, Proof, select, reference

OLD=native.w.OLD
D=Duty(OLD,'exact',11)
CANDIDATES={'b1':(11,1,1),'a2':(10,2,2)}
ORIGINAL=(10,0,0)
NATIVE_REPORTS=((4,1,'Q','s0'),(5,1,'Q','keep'))

def begin(db, paid, fault):
    c=native.w.j.connect(db);native.w.init(c);c.close()
    if paid:
        native.settle(db,ORIGINAL,0,'after','core')
    else:
        native.invoke(db,'ambient',0,'abort',crash=52)
    native.invoke(db,'transition',11,1,1)
    if fault:
        native.invoke(db,'transition',10,2,2)
    # A real, effect-owner read supplies the diagnostic token. No flag
    # indicating fault occurrence is supplied to the deciding function.
    current=tuple(native.invoke(db,'current'))
    return next(token for token,key in CANDIDATES.items() if key==current)

def traffic(actual, mask, remote, cap):
    schedule=[(1,int(not mask),'P',actual),*NATIVE_REPORTS]
    schedule.extend((t,1,'P' if token=='b1' else 'Q',token)
                    for t,token in enumerate(remote,10))
    return query(schedule,cap)

def predicted(allowed):
    """Finite possible worlds at the controller's decision cut.
    No actual historical answer is fed to the selector. Readability of
    an already committed result is common; a pending result needs the
    full current grant and readiness authoritatively checked at effect.
    """
    return {
        chosen:tuple(Outcome(10, True, 5, Proof(OLD,'exact',('forecast-only',))
                            if paid or chosen==live else None)
                      for live,paid in product(allowed,(False,True)))
        for chosen in CANDIDATES
    }

def run_world(db,paid,fault,mask,kind,remote=(),cap=8,arm='core'):
    token=begin(db,paid,fault)
    wire=traffic(token,mask,remote,cap)
    remote_view=tuple(wire[t] for t in (1,4,5))
    assert wire[4]=='Q:s0' and wire[5]=='Q:keep'
    assert native.invoke(db,'ambient',3)[2:]==[3,4]
    c=native.w.j.connect(db)
    before=c.execute('select count(*) from motion').fetchone()[0]
    c.close()
    replies=[]
    if kind in ('local','local-direct','remote'):
        if kind=='remote':
            if remote_view[0]=='-':
                allowed=tuple(CANDIDATES)
            else:
                allowed=(remote_view[0].split(':')[1],)
        else:
            # Perform the read at the owning source after the independent
            # side effect, then leave the original native effect guard in
            # charge of validating both identity and readiness.
            view=tuple(native.invoke(db,'current'))
            allowed=tuple(k for k,v in CANDIDATES.items() if v==view)
            assert len(allowed)==1
        f=reference if kind=='local-direct' else select
        label=f(D,10,5,predicted(allowed))
        if kind=='remote' and label:
            wire=traffic(token,mask,(label,),cap)
            assert wire[10]!='-'
        if label:
            replies.append(native.settle(db,CANDIDATES[label],10,'none',arm))
    elif kind=='blind':
        for t,cue in enumerate(remote,10):
            if wire[t]!='-':
                assert wire[t].endswith(':'+cue)
                replies.append(native.settle(db,CANDIDATES[cue],t,'none',arm))
    else:
        raise ValueError(kind)
    c=native.w.j.connect(db)
    receipt=native.w.j.resolved(c,OLD)
    origin=c.execute('select actor,generation,physical,phase from origins').fetchone()
    count=c.execute('select count(*) from receipt').fetchone()[0]
    assert native.w.plant.native(c).agents[3].x==3
    after=c.execute('select count(*) from motion').fetchone()[0]
    c.close()
    assert count == int(receipt is not None)
    assert after-before==int(not paid and receipt is not None)
    if paid:
        assert origin==(*ORIGINAL,0) and receipt==[1,0,2,1]
    elif receipt:
        assert origin[:3]==CANDIDATES[token] and origin[3] in (10,11)
        assert receipt[1]==CANDIDATES[token][2]
    for result in replies:
        if result[0] in ('historical','fresh'):
            assert result[1]==receipt
    return remote_view,tuple(replies),origin,receipt,wire

def after_read_boundary():
    # Existing source placement of the second switch after a qualified
    # read invalidates the old plan; safety comes from the worker guard.
    with TemporaryDirectory() as d:
        db=Path(d)/'late'
        assert begin(db,False,False)=='b1'
        old=tuple(native.invoke(db,'current'))
        assert old==CANDIDATES['b1']
        assert native.invoke(db,'ambient',3)[2:]==[3,4]
        native.invoke(db,'transition',10,2,2)
        assert native.settle(db,old,10,'none','core')==['stale',None]
        c=native.w.j.connect(db)
        assert native.w.j.resolved(c,OLD) is None
        assert native.w.plant.native(c).agents[3].x==3
        c.close()
    print('A switch after the local read is refused by the native worker, not counted as service.')

def main():
    results=Counter()
    masked={}
    for paid,fault,mask in product((False,True),repeat=3):
        with TemporaryDirectory() as d:
            d=Path(d)
            loc=run_world(d/'local',paid,fault,mask,'local')
            direct=run_world(d/'direct',paid,fault,mask,'local-direct',arm='direct')
            ordinary=run_world(d/'remote',paid,fault,mask,'remote')
            assert loc==direct
            assert loc[2] and loc[1][0][0]==('historical' if paid else 'fresh')
            assert bool(ordinary[1])== (not mask)
            assert (ordinary[3] is not None)==(paid or not mask)
            if mask:
                masked[paid,fault]=loc[0]
            results['matched local worlds']+=1
            results['locally returned exact results']+=1
    assert len(set(masked.values()))==1
    for first in CANDIDATES:
        other=next(k for k in CANDIDATES if k!=first)
        for fault in (False,True):
            with TemporaryDirectory() as d:
                d=Path(d)
                narrow=run_world(d/'narrow',False,fault,True,'blind',(first,other))
                wider=run_world(d/'wider',False,fault,True,'blind',(first,other),cap=10)
                assert narrow[4][10]!='-' and narrow[4][11]=='-'
                assert wider[4][10]!='-' and wider[4][11]!='-'
                assert (narrow[3] is not None)==(first==('a2' if fault else 'b1'))
                assert wider[3] is not None
                results['blind arm wins at 8 bytes']+=int(narrow[3] is not None)
                results['blind arm wins at 10 bytes']+=1
                results['matched blind arms']+=1
    for name,value in sorted(results.items()):
        print(f'{name}: {value}')
    print('Identical masked remote prefix for fault absent/present and old pending/settled.')
    print('The first misdirected remote request consumes capacity but makes no native move.')
    after_read_boundary()

if __name__=='__main__':
    main()
