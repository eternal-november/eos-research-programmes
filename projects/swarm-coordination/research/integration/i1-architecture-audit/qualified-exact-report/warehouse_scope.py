"""Unmerged probe: bind one authorized macro at the native worker's effect cut."""
from contextlib import closing
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3
import sys

fixture=Path(sys.argv[1]).resolve()
sys.argv[1]=str(fixture/'source')
sys.path.insert(0,str(fixture))
import run as native

OLD=native.w.OLD
GRANTS=((11,1,1),(10,2,2))
APPLY_HEAD=("def apply(db,principal,epoch,route,phase,crash,arm):\n"
            "    db.execute('begin immediate')\n")
src=(fixture/'worker.py').read_text()
assert src.count(APPLY_HEAD)==1
# Strip only the transaction opener, preserving the exact effect guard
# and journal logic, and give the body a distinct name.
body=src.replace(APPLY_HEAD,"def apply_owned(db,principal,epoch,route,phase,crash,arm):\n")
env={'__name__':'probe_effect_body','__file__':str(fixture/'worker.py')}
exec(compile(body,str(fixture/'worker.py'),'exec'),env)
apply_owned=env['apply_owned']

def install(db,scope,can_read):
    db.execute('CREATE TABLE local_permit (key TEXT PRIMARY KEY, historical INT)')
    db.execute('CREATE TABLE allowed_grant (actor INT, epoch INT, carrier INT, PRIMARY KEY(actor,epoch,carrier))')
    db.execute('INSERT INTO local_permit VALUES (?,?)',(OLD,can_read))
    db.executemany('INSERT INTO allowed_grant VALUES (?,?,?)',scope)
    db.commit()

def consume(db,at,arm,before_effect=None):
    db.execute('BEGIN IMMEDIATE')
    current=native.w.read(db)
    hist=db.execute('SELECT historical FROM local_permit WHERE key=?',(OLD,)).fetchone()
    if hist is None:
        db.rollback()
        return ('outside-scope',None)
    prior=native.w.j.resolved(db,OLD)
    if prior is not None and not hist[0]:
        db.rollback()
        return ('outside-scope',None)
    scope=db.execute('SELECT 1 FROM allowed_grant WHERE actor=? AND epoch=? AND carrier=?',current).fetchone()
    if prior is None and scope is None:
        db.rollback()
        return ('outside-scope',None)
    if before_effect:
        before_effect()
    return apply_owned(db,*current,at,'none',arm)

def force(path,paid,fault,scope,hist,arm):
    with closing(native.w.j.connect(path)) as c:
        native.w.init(c)
        install(c,scope,hist)
    if paid:
        native.settle(path,(10,0,0),0,'after','core')
    else:
        native.invoke(path,'ambient',0,'abort',crash=52)
    native.invoke(path,'transition',*GRANTS[0])
    older=tuple(native.invoke(path,'current'))
    assert older==GRANTS[0]
    assert native.invoke(path,'ambient',3)[2:]==[3,4]
    if fault:
        native.invoke(path,'transition',*GRANTS[1])
        stale=native.settle(path,older,9,'none','core')
        assert stale==(['historical',[1,0,2,1]] if paid else ['stale',None])
    with closing(native.w.j.connect(path)) as c:
        before=c.execute('SELECT count(*) FROM motion').fetchone()[0]
        result=consume(c,10,arm)
        after=c.execute('SELECT count(*) FROM motion').fetchone()[0]
        actual=native.w.j.resolved(c,OLD)
        assert c.execute('SELECT count(*) FROM receipt').fetchone()==(int(actual is not None),)
        assert native.w.plant.native(c).agents[3].x==3
    expected='historical' if paid and hist else 'fresh' if not paid and GRANTS[int(fault)] in scope else 'outside-scope'
    assert result[0]==expected
    assert after-before==int(expected=='fresh')
    if expected=='historical':
        assert result[1]==[1,0,2,1]
    return result,actual

def actual_writer_cut():
    with TemporaryDirectory() as d:
        path=Path(d)/'lock'
        with closing(native.w.j.connect(path)) as c:
            native.w.init(c)
            install(c,GRANTS,True)
        native.invoke(path,'ambient',0,'abort',crash=52)
        native.invoke(path,'transition',*GRANTS[0])
        with closing(native.w.j.connect(path)) as c, closing(native.w.j.connect(path)) as peer:
            peer.execute('PRAGMA busy_timeout=0')
            def peer_attempt():
                try:
                    native.w.transition(peer,GRANTS[1])
                except sqlite3.OperationalError as err:
                    assert err.sqlite_errorcode==sqlite3.SQLITE_BUSY
                else:
                    raise AssertionError('an overlapping source writer passed the lock')
            assert consume(c,10,'core',before_effect=peer_attempt)[0]=='fresh'
            peer.execute('BEGIN IMMEDIATE')
            peer.rollback()
            assert native.w.read(c)==GRANTS[0]
            assert native.w.j.resolved(c,OLD) is not None
    print('The same physical-state writer is blocked between selection and effect; it can begin again after commit.')

if __name__=='__main__':
    for paid,fault,scope,hist in product((False,True),(False,True),(GRANTS,GRANTS[:1],()),(False,True)):
        with TemporaryDirectory() as d:
            d=Path(d)
            a=force(d/'typed',paid,fault,scope,hist,'core')
            b=force(d/'direct',paid,fault,scope,hist,'direct')
            assert a==b
    print('24 scoped post-read placements: transaction-local selection and direct method agree.')
    print('Changed grant can serve within preinstalled scope; a retired grant or absent entitlement cannot.')
    actual_writer_cut()
