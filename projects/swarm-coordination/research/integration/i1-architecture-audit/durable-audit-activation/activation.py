"""Independent source-owned obligation and evidence, with a durable cutoff."""
import sqlite3,sys,os,json
from contextlib import closing,contextmanager

SCOPE=('crossing-17','entry-cut','map-8')
@contextmanager
def txn(db):
    db.execute('begin immediate')
    try:
        yield
        db.commit()
    except BaseException:
        db.rollback()
        raise

def init(path,epoch):
    with closing(sqlite3.connect(path,isolation_level=None)) as d:
        d.executescript('create table grant(version int); create table audit(name text primary key, epoch int); create table sealed(name text primary key);')
        d.execute('insert into grant values (?)',(epoch,))
def op(path,act,claim=None,crash='normal'):
    with closing(sqlite3.connect(path,isolation_level=None)) as d:
        d.execute('pragma synchronous=full')
        with txn(d):
            row=d.execute('select epoch from audit where name=?',(SCOPE[0],)).fetchone()
            sealed=d.execute('select 1 from sealed where name=?',(SCOPE[0],)).fetchone()
            if act=='activate':
                if claim!=d.execute('select version from grant').fetchone()[0]:
                    return ('wrong authority',None)
                if row is not None:
                    return ('same duty',row[0])
                if sealed:return ('activation closed',None)
                if crash=='before': os._exit(72)
                d.execute('insert into audit values (?,?)',(SCOPE[0],claim))
                reply=('audit owed',claim)
            elif act=='seal':
                d.execute('insert or ignore into sealed values (?)',(SCOPE[0],))
                reply=('audit owed',row[0]) if row else ('no audit',None)
            elif act=='rotate':
                assert claim>d.execute('select version from grant').fetchone()[0]
                d.execute('update grant set version=?',(claim,))
                reply=('rotated',claim)
            elif act=='read':
                reply=('audit owed',row[0]) if row else ('no audit',None) if sealed else ('open',None)
            else: raise ValueError(act)
        if crash=='after': os._exit(73)
        return reply

def init_history(db,cut):
    # This record comes from a separate qualified activation-free source.
    with closing(sqlite3.connect(db,isolation_level=None)) as d:
        d.execute('create table entry(scope text primary key, exact_cut int)')
        if cut is not None:d.execute('insert into entry values (?,?)',(json.dumps(SCOPE),cut))
def history(db):
    with closing(sqlite3.connect(db,isolation_level=None)) as d:
        r=d.execute('select exact_cut from entry where scope=?',(json.dumps(SCOPE),)).fetchone()
        return r[0] if r else None
if __name__=='__main__':
    _,path,claim,crash=sys.argv
    print(json.dumps(op(path,'activate',int(claim),crash)))
