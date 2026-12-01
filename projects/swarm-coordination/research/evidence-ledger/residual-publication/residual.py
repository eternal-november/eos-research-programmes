"""Carry a still-owed publication as its own durable bounded incident."""
from dataclasses import dataclass
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
import sqlite3
from hooked import run_native
from image import compile_image
from machine import Cave,Brake

DUE=8125
LATER=12625
OLD,NEW=1,2
MODES=('ready','offer-loss','accept-loss','old-accept','read-loss','publish-loss')

@dataclass(frozen=True)
class Result:
    timely:bool
    custody:bool
    original_pending_at_due:bool
    late_published:bool
    live_owner:int|None

def paid(radio,cut,src,dst,body,loss=False):
    tx,rx,payload,*_=radio.send(cut,src,dst,body,loss)
    assert tx==1 and rx==int(not loss)
    assert payload==(None if loss else body)
    return payload

def preserve(root,radio,route,plant,term,which,mode):
    if term is not None:return Result(True,False,False,False,None)
    key=bytes(plant.key)
    gen=2
    body=key+bytes([gen,OLD,NEW])
    read_kind=b'R'
    with sqlite3.connect(root/'receipt-owner.db') as reg,sqlite3.connect(root/'incoming-duty.db') as new:
        reg.executescript('''
            create table publication (key blob primary key, gen int, holder int,
             original_due int, latest int, accepted blob, completed blob);
        ''')
        reg.execute('insert into publication values(?,?,?,?,?,?,?)',(key,gen,OLD,DUE,LATER,None,None))
        new.execute('create table accepted (key blob, gen int, original_due int, latest int, offer blob,primary key(key,gen))')
        # An earlier incarnation really did store an acceptance. It is
        # historical evidence, not current ownership of this aperture.
        old_ack=key+bytes([gen-1,OLD,NEW])
        with new:new.execute('insert into accepted values(?,?,?,?,?)',(key,gen-1,DUE,LATER,old_ack))
        assert route("read")[0]==1
        # The layer is report/audit custody. It cannot mint effect authority.
        # Recognized sender and recipient ports are fixed by the test.
        out=paid(radio,'9.25','J','A',body,mode=='offer-loss')
        reply=None
        if out:
            assert out==body
            # New owner actually persists the independent incident. Its
            # agreement is bound to the *original* due and the late aperture;
            # those are pre-enrolled constants, not transmitted from thin air.
            with new:
                new.execute('insert into accepted values(?,?,?,?,?)',(key,gen,DUE,LATER,out))
            with sqlite3.connect(root/'incoming-duty.db') as reopened:
                row=reopened.execute('select gen,original_due,latest,offer from accepted where key=? and gen=?',(key,gen)).fetchone()
            assert row==(gen,DUE,LATER,out)
            use=gen-int(mode=='old-accept')
            ack,=new.execute('select offer from accepted where key=? and gen=?',(key,use)).fetchone()
            assert ack==(old_ack if use!=gen else out)
            reply=paid(radio,'10.375','A','J',ack,mode=='accept-loss')
        with reg:
            accepted=reply==body
            if accepted:
                assert reg.execute('update publication set holder=?,accepted=? where key=? and gen=? and holder=?',
                                   (NEW,reply,key,gen,OLD)).rowcount==1
        with sqlite3.connect(root/'receipt-owner.db') as reopened:
            owner,evidence=reopened.execute('select holder,accepted from publication where key=?',(key,)).fetchone()
        assert accepted==(owner==NEW and evidence==body)
        if not accepted:
            assert owner==OLD
            assert route("read")[0]==1
            return Result(False,False,True,False,OLD)

        # Qualified current duty holder has a lawful next read, not
        # permission to perform or replay an uncertain physical effect.
        assert new.execute('select original_due,latest from accepted where key=? and gen=?',(key,gen)).fetchone()==(DUE,LATER)
        read_issue=paid(radio,'11.5','A','P',read_kind+key,mode=='read-loss')
        got=None
        if read_issue:
            assert read_issue==read_kind+key
            # Result query to the actual effect authority. A local old token
            # or report custody alone never supplies terminal evidence.
            _,past=plant.read()
            if past:
                assert len(past)==1
                exact=past[0][2]
                assert exact[:1]==bytes([1]) and exact[1:4]==key
                got=paid(radio,'11.75','P','A',exact)
                assert got==exact
        settled=None
        if got:
            # Report consumer, not sender, observes actual matching bytes.
            settled=paid(radio,'12.625','A','C',got,mode=='publish-loss')
        if settled:
            assert settled==got and settled[1:4]==key
            assert route("read")[0]==1 and route("release")== (1,)
            if which=="overlap":assert route("overlap")==(1,4)
            with reg:
                assert reg.execute('update publication set completed=? where key=? and holder=? and completed is null',
                                   (settled,key,NEW)).rowcount==1
        assert route("read")[0]==int(not settled)
        return Result(False,True,True,bool(settled),None if settled else NEW)

def expect(prior,mode,lost,extra):
    qualified=mode not in ('missed-state','wrong')
    settled=prior or mode=='serial'
    timely=qualified and settled and not lost
    custody=not timely and extra not in ('offer-loss','accept-loss','old-accept')
    delivered=custody and settled and extra not in ('read-loss','publish-loss')
    return Result(timely,custody,not timely,delivered,
                  None if timely or delivered else (NEW if custody else OLD))

def main():
    image=compile_image()
    from image import MODES as BASE
    observed={}
    for source,prior,base,extra,lost in product((Cave(),Brake()),(False,True),BASE,MODES,(False,True)):
        with TemporaryDirectory() as t:
            path=Path(t); a=path/'left'; b=path/'right'; a.mkdir(); b.mkdir()
            run=lambda root,direct:run_native(root,source,prior,base,'overlap',lost,direct,image,
                lambda *args:preserve(*args,extra))
            x,y=run(a,False),run(b,True)
            assert x==y
            result=x[0]
            assert result==expect(prior,base,lost,extra),(source.source,prior,base,lost,extra,result,expect(prior,base,lost,extra))
            observed[source.source,prior,base,extra,lost]=result
    assert len(observed)==288
    groups=(sum(z.timely for z in observed.values()),
            sum(z.custody for z in observed.values()),
            sum(z.late_published for z in observed.values()),
            sum(z.live_owner==OLD for z in observed.values()),
            sum(z.live_owner==NEW for z in observed.values()))
    assert groups==(60,114,18,114,96)
    assert sum(groups[:1]+groups[-3:])==len(observed),groups
    print(len(observed),"paired scoped replays; timely, acknowledged custody, late publication, old still owed, new still owed:",groups)
    print("an authentic but stale acceptance, silence, and late success never satisfy original deadline")

if __name__=='__main__':main()
