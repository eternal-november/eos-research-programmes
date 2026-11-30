"""Join trusted occurrence scope, actual callbacks and a durable local sink."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import check_output
from contextlib import closing
from itertools import product
import sqlite3,sys
R=Path(__file__).resolve().parent
sys.path.insert(0,str(R/'inputs'))
from coordinator import plant
from brake import step

def native(cap,when,coding,gate):
    r=check_output([str(R/'radio/bank'),str(cap),when,coding,str(int(gate))],text=True).split()
    side, seen, rx, tx, drained, removed=r
    assert side=="1"
    return seen, *map(int,(rx,tx,drained,removed))

def channel(root,active,fence,absence):
    with closing(sqlite3.connect(root)) as d:
        d.executescript("""create table live(occ int, old_emission_fenced int, quiet int);
                           create table receipt(occ primary key, value int);""")
        d.execute("insert into live values(?,?,?)",(active,fence,absence))
        d.commit()

def apply(root,seen,coding,strict):
    with closing(sqlite3.connect(root,isolation_level=None)) as d:
        d.execute("begin immediate")
        occ,_,quiet=d.execute("select * from live").fetchone()
        if coding=="reuse" and strict and not quiet:
            d.rollback()
            return None
        chosen=next((b for b in seen if
                    (int(b) if coding=="scoped" else occ)==occ),None) if seen!="-" else None
        if chosen is None:
            d.rollback()
            return None
        # The fixture has two registered occurrences with the same exact
        # data value. The byte selects the registered occurrence/content
        # pair. It is not a wire format for arbitrary values.
        d.execute("insert or ignore into receipt values(?,0)",(occ,))
        assert d.execute("select occ,value from receipt").fetchall()==[(occ,0)]
        d.commit()
        return occ,0

def truth(root):
    assert plant(root,'start')=='ready'
    assert plant(root,'apply',0,0,1,0,'direct')==[0,1,1,1]
    second=plant(root,'apply',1,0,1,0,'direct')
    assert second[0]==0
    _,tape=plant(root,'evaluate')
    assert [x[0] for x in tape]==[0,1]
    x=(1,1,0); vals=[]
    for _,_,a,lost in tape:
        x=step(x,a,bool(lost),True)
        vals.append(x[0])
    assert vals==[0,0]
    return vals

def run(root,cap,when,coding,fence,gate):
    d=root/'sink'
    absence=when in ('clear','drain') and fence
    channel(d,1,fence,absence)
    # The trusted emission fence is read before dispatch; there is no
    # asynchronous fence withdrawal inside the test cut.
    with closing(sqlite3.connect(d)) as db:
        owns=bool(db.execute('select old_emission_fenced from live').fetchone()[0])
    use_gate=bool(gate and owns and coding=='scoped')
    seen,rx,tx,drained,removed=native(cap,when,coding,use_gate)
    assert drained==(1 if when=='drain' else 0)
    pending=[0,1] if when=='late' else [0] if when=='only-old' else [1]
    if use_gate:pending=[x for x in pending if x!=0]
    callbacks=pending[:cap-4]
    assert rx==4+len(callbacks) and tx==len(pending)
    assert seen==(''.join(str(x) if coding=='scoped' else '0' for x in callbacks) or '-')
    assert removed==(int(use_gate and when in ('late','only-old')))
    safe=apply(d,seen,coding,True)
    if coding=='scoped':assert bool(safe)==(1 in callbacks)
    else:assert bool(safe)==(absence and 1 in callbacks)
    return safe, callbacks

def main():
    rows=0
    with TemporaryDirectory() as tmp:
        t=Path(tmp); values=truth(t/'source')
        for cap,when,coding,fence,gate in product((5,6),('clear','late','only-old','drain'),
                ('scoped','reuse'),(False,True),(False,True)):
            p=t/str(rows);p.mkdir()
            result,callbacks=run(p,cap,when,coding,fence,gate)
            if result is not None: assert (1,values[1])==result and 1 in callbacks
            rows+=1
        assert rows==64
        # Same actual network observation with distinct origin. A live
        # local grant does not retrofit meaning onto an old queued packet.
        old=native(5,'only-old','reuse',False)
        new=native(5,'clear','reuse',False)
        assert old==new==('0',5,1,0,0)
        for i,raw in enumerate((old,new)):
            p=t/f'mutation{i}';channel(p,1,True,False)
            assert apply(p,raw[0],'reuse',False)==(1,0)
        # Tight deadline can pass with an enforceable admission fence,
        # not merely with a store that rejects obsolete receipts.
        assert native(5,'late','scoped',False)[:4]==('0',5,2,0)
        assert native(5,'late','scoped',True)[:4]==('1',5,1,0)
        assert native(6,'late','scoped',False)[:4]==('01',6,2,0)
        assert native(5,'drain','reuse',False)==('0',5,1,1,0)
    print('64 native broker histories preserved the separate report.')
    print('Equal bytes and a live grant did not identify a source occurrence.')
    print('Scoped admission fit at 5 bytes; application-only rejection needed 6 in the late queue.')
    print('Prior drain made reuse possible only with a qualified emission fence.')
if __name__=='__main__':main()
