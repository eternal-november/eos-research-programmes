"""Independent durable writers. Only qualified messages cross the boundary."""
from contextlib import contextmanager
import sqlite3
from itertools import product
from compose import compare,compare_rows,OFFSETS

DUTY='crossing-17'
TRANSFER=('entry-scope-11',DUTY)
def db(path):
    return sqlite3.connect(path,isolation_level=None)
@contextmanager
def txn(c):
    c.execute('begin immediate')
    try:
        yield
        c.commit()
    except BaseException:
        c.rollback()
        raise

def state(c):
    return c.execute('select * from consumer').fetchone()

def init_consumer(c):
    c.executescript("""create table consumer (entry int, fenced int);
                      insert into consumer values (null,0);""")

def commit_entry(c, presented):
    with txn(c):
        entry,fenced=state(c)
        if entry is not None: return ('exact prior',entry)
        current=3 if fenced else 4
        if current!=presented: return ('stale offer',None)
        c.execute('update consumer set entry=?',(current,))
        return ('committed',current)

def fence(c):
    with txn(c):
        c.execute('update consumer set fenced=1')

def proof(c):
    with txn(c):
        entry,fenced=state(c)
        if not fenced:
            return None
        # Terminal wrt future entry 4. Do not claim there was no old takeup.
        return TRANSFER+(entry==4,)

def init_supplier(s):
    s.executescript("""create table supplier (old_possible int,slot int,revision int);
                       insert into supplier values (1,5,0);""")

def accept(s, p):
    if p is None or tuple(p[:2])!=TRANSFER or len(p)!=3 or type(p[2]) is not bool:
        return False
    with txn(s):
        # Caller provides a qualified message from the installed writer
        # for this exact transfer. Snapshot messages are not proofs.
        if not p[2]:
            s.execute('update supplier set old_possible=0')
    return True

def amend(s,slots):
    with txn(s):
        old,slot,revision=s.execute('select * from supplier').fetchone()
        chosen,rows=compare((3,4) if old else (3,), slots)
        if chosen is not None:
            s.execute('update supplier set slot=?, revision=?',(chosen,revision+1))
        return chosen,rows

SOURCE=('crossing-17','cell-2-1','map-generation-8')
def upgrade_after_entry(s, event, cut):
    with txn(s):
        old,slot,rev=s.execute('select * from supplier').fetchone()
        if event is None or tuple(event[:3])!=SOURCE or len(event)!=4:
            return 'unqualified'
        if cut!=5 or slot!=6 or not isinstance(event[3],int) or event[3]>cut:
            return 'past or unsupported decision cut'
        observed=event[3]
        rows=tuple((e,o) for e,o in product((3,4) if old else (3,),OFFSETS)
                   if e+o==observed)
        if not rows: return 'incompatible'
        chosen,_=compare_rows(rows,(7,))
        if chosen is None: return 'would miss'
        s.execute('update supplier set slot=?, revision=?',(chosen,rev+1))
        return 'changed'
