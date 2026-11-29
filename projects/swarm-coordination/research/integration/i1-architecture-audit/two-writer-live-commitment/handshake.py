"""Two source writers. Messages cross the interface; database handles do not."""
from pathlib import Path
import sqlite3
from contextlib import contextmanager
from writer import plant, select_and_apply

token = ('crossing-17', 'support-R', 8) # fixed mission, logical-resource ID, incarnation

@contextmanager
def transaction(db):
    db.execute('begin immediate')
    try:
        yield
        if db.in_transaction: db.commit()
    except BaseException:
        if db.in_transaction: db.rollback()
        raise

class Support:
    def __init__(self, file):
        self.file=file
        self.db=sqlite3.connect(file,isolation_level=None)
    def install(self):
        self.db.executescript("""create table support (bound int,held int,release_pending int,side int);
            insert into support values (8,0,0,0);""")
    def offer(self):
        with transaction(self.db):
            bound,held,pending,_=self.state()
            assert (bound,held,pending)==(8,0,0)
            self.db.execute('update support set held=1')
        return token
    def state(self):
        return tuple(self.db.execute('select * from support').fetchone())
    def request_rebind(self):
        with transaction(self.db):
            if self.state()[1]:
                self.db.execute('update support set release_pending=1')
                return 'held'
            self.db.execute('update support set bound=9')
            return 'rebound'
    def accept_terminal(self, message):
        # Transport premise: message really came from the installed consumer.
        if message is None or tuple(message[0])!=token or message[1] not in ('committed','closed'):
            return 'no_proof'
        with transaction(self.db):
            bound,held,pending,_=self.state()
            if bound==9: return 'already_rebound'
            if not held: return 'no_proof'
            self.db.execute('update support set held=0,bound=?',(9 if pending else 8,))
            return 'released'
    def other_effect(self):
        with transaction(self.db):
            self.db.execute('update support set side=side+1')

# Move only the begin of the pinned selector out to its caller. The new
# wrapper qualifies the consumer-side lifecycle under that same lock.
def within_transaction():
    file=Path(__file__).with_name('writer.py')
    src=file.read_text()
    old="    db.execute('begin immediate')\n    try:"
    new="    assert db.in_transaction\n    try:"
    assert src.count(old)==1
    scope={'__file__':str(file),'__name__':'inside_binding'}
    exec(compile(src.replace(old,new),str(file),'exec'),scope)
    return scope['select_and_apply']
apply_inside=within_transaction()

class Consumer:
    def __init__(self,file):
        self.db=plant.connect(file)
    def install(self):
        self.db.executescript('create table commitment (id text primary key,resource text,version int,ended int)')
    def receive(self, offer):
        # Transport premise: offer really came from the support writer.
        assert tuple(offer)==token
        with transaction(self.db):
            self.db.execute('insert or ignore into commitment values (?,?,?,0)',token)
    def _state(self):
        q=self.db.execute('select * from commitment').fetchone()
        if not q: return ('unbound',None)
        assert tuple(q[:3])==token
        row=self.db.execute('select slot,gen,a,erased from effects where slot=1 and a!=0').fetchone()
        if row:
            assert not q[3]
            return ('committed',row)
        return ('closed' if q[3] else 'live',None)
    def status(self):
        with transaction(self.db): return self._state()
    def consume(self):
        with transaction(self.db):
            status,_=self._state()
            if status!='live': return status
            outcome,p=apply_inside(self.db,4)
            assert (outcome=='admitted')==(p is not None)
            return outcome
    def terminal(self, allow_cancel=False):
        with transaction(self.db):
            status,p=self._state()
            if allow_cancel and status=='live':
                self.db.execute('update commitment set ended=1')
                status='closed'
            return (token,status,p) if status in ('committed','closed') else None
