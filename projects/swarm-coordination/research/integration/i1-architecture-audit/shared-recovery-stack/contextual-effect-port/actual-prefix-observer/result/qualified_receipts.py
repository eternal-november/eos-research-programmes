"""Source-local issue receipts for this registered two-actuator assembly."""
from contextlib import closing
from dataclasses import dataclass
import sqlite3

class Unqualified(RuntimeError):
    """This owner/cut does not provide the declared receipt."""

def db(path):
    return sqlite3.connect(path,isolation_level=None)

@dataclass(frozen=True)
class SidePaid:
    claimant: str
    slot: int
    generation: int
    action: int

@dataclass(frozen=True)
class AppliedIdle:
    slot: int
    generation: int

class SourceReceipts:
    def __init__(self, source):
        self.main=source.p
        self.side=source.side
        self.journal=source.lock.with_name('prefix-receipts')
        with closing(db(self.journal)) as book:
            book.execute('pragma synchronous=full')
            book.execute('create table if not exists BeforeSide(slot integer primary key, generation integer, p integer, f integer)')
            book.execute('create table if not exists Offered(slot integer primary key, generation integer, side_slot integer, side_gen integer)')

    def side_paid(self):
        # This fixture has one dedicated auxiliary duty and a single
        # admissible write producing its protected result. The adapter
        # filters rows at the owner; the controller gets a named receipt.
        with closing(db(self.side)) as src:
            effect=src.execute('select slot,gen,a,erased from effects order by slot').fetchall()
            state=src.execute('select p,f,g,slot from plant').fetchone()
            if effect==[(0,0,1,0)] and state==(0,0,-1,1):
                return SidePaid('independent-stop',0,0,1)
            raise Unqualified('no exact auxiliary stop')

    def capture_late(self, stamp, speeds):
        # Scoped adapter, inside the same owner lock. Record the authorized
        # late view only; never log the hidden grant or hidden relative gap.
        if stamp!=(1,2):raise Unqualified('not the registered late view')
        with closing(db(self.side)) as aux:
            if aux.execute('select slot from plant').fetchone()!=(0,):
                raise Unqualified('before-side evidence cannot be backfilled')
        with closing(db(self.main)) as src:
            if src.execute('select slot,gen,p,f from plant').fetchone()!=(*stamp,*speeds):
                raise Unqualified('late evidence was not this owner/cut')
        with closing(db(self.journal)) as book:
            book.execute('pragma synchronous=full')
            book.execute('insert or ignore into BeforeSide values(?,?,?,?)',(*stamp,*speeds))
            if book.execute('select * from BeforeSide').fetchall()!=[(*stamp,*speeds)]:
                raise Unqualified('captured precursor differs')

    def read_before(self):
        with closing(db(self.main)) as src:
            if src.execute('select gen,a from effects where slot=0').fetchone()!=(1,1):
                raise Unqualified('missing first qualified root')
        with closing(db(self.journal)) as book:
            rows=book.execute('select * from BeforeSide').fetchall()
        if len(rows)!=1 or rows[0][:2]!=(1,2):
            raise Unqualified('missing earlier qualified observation')
        return rows[0][:2],(2,rows[0][2:4],None,False)

    def offer_idle(self, stamp):
        # Under the assembly effect boundary, after qualifying the independent
        # result and *before* the main owner applies this specific idle.
        # There is no claim of a transaction across those two actuator stores.
        slot,gen=stamp
        if slot!=1 or gen!=2:raise Unqualified('outside the registered refused cut')
        prior,_=self.read_before()
        if prior!=stamp:raise Unqualified('idle does not follow captured view')
        receipt=self.side_paid()
        with closing(db(self.main)) as src:
            same=src.execute('select slot,gen from plant').fetchone()==stamp
            past=src.execute('select 1 from effects where slot=?',(slot,)).fetchone()
            if not same or past:raise Unqualified('cannot qualify order after idle')
        with closing(db(self.journal)) as book:
            book.execute('pragma synchronous=full')
            book.execute('insert or ignore into Offered values(?,?,?,?)',
                         (slot,gen,receipt.slot,receipt.generation))
            row=book.execute('select * from Offered where slot=?',(slot,)).fetchone()
            if row!=(slot,gen,receipt.slot,receipt.generation):
                raise Unqualified('another qualified offer used this slot')

    def read_idle(self, stamp):
        slot,gen=stamp
        if slot!=1 or gen!=2:raise Unqualified('outside the registered refused cut')
        s=self.side_paid()
        with closing(db(self.journal)) as book:
            offered=book.execute('select * from Offered where slot=?',(slot,)).fetchone()
        if offered!=(slot,gen,s.slot,s.generation):
            raise Unqualified('no prior matched offer with independent result')
        with closing(db(self.main)) as src:
            # Do not read the physical gap, erase bit or hidden grant.
            got=src.execute('select gen,a from effects where slot=?',(slot,)).fetchone()
            end=src.execute('select slot from plant').fetchone()
            if got!=(gen,0) or end!=(slot+1,):
                raise Unqualified('expected exactly the offered idle as the latest main step')
        return s,AppliedIdle(slot,gen)
