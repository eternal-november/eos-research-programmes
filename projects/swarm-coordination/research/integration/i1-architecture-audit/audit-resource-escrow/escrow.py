"""Two durable owners: scope-aware holds, activation, and one-use dispatch."""
import sys,os,json,sqlite3
from contextlib import closing,contextmanager
from dataclasses import dataclass,astuple

@dataclass(frozen=True)
class Ticket:
    duty:str
    evidence:str
    resource:str
    generation:int
    size:int
    window:int

def issue(duty):
    return Ticket(duty,'entry-cut/'+duty,'Base:7',8,1,3)

@contextmanager
def tx(file):
    with closing(sqlite3.connect(file,isolation_level=None)) as d:
        d.execute('pragma synchronous=full')
        d.execute('begin immediate')
        try:
            yield d
            d.commit()
        except BaseException:
            d.rollback()
            raise

def receiver(file,cap,protected=4,resource="Base:7",generation=8,window=3):
    with closing(sqlite3.connect(file)) as d:
        assert 0<=protected<=cap
        d.executescript("create table cap (n int,protected int,resource text,generation int,window int);"
                        "create table slots (name text primary key, token text, state text, size int);")
        d.execute('insert into cap values (?,?,?,?,?)',(cap,protected,resource,generation,window));d.commit()
def authority(file):
    with closing(sqlite3.connect(file)) as d:
        d.executescript('create table duties (name text primary key,token text,status text);')

def wire(t):return json.dumps(astuple(t),separators=(',',':'))

def hold(file,t,die=False):
    with tx(file) as d:
        old=d.execute('select token,state from slots where name=?',(t.duty,)).fetchone()
        if old:
            return 'held' if old==(wire(t),'held') else 'closed or unavailable'
        cap,protected,resource,generation,window=d.execute('select * from cap').fetchone()
        if t.size<=0 or (t.resource,t.generation,t.window)!=(resource,generation,window):
            return 'unqualified'
        used,=d.execute("select coalesce(sum(size),0) from slots where state in ('held','submitted')").fetchone()
        if used+t.size>cap-protected:return 'full'
        d.execute("insert into slots values (?,?,'held',?)",(t.duty,wire(t),t.size))
    if die:os._exit(73)
    return 'held'

def activate(file,t,die=False):
    # The caller must pass the authenticated ticket actually allocated
    # by the receiver. It cannot be withdrawn while this owner is open.
    with tx(file) as d:
        prior=d.execute('select token,status from duties where name=?',(t.duty,)).fetchone()
        if prior:
            return 'active' if prior==(wire(t),'active') else 'closed or unavailable'
        assert t==issue(t.duty)
        d.execute("insert into duties values (?,?,'active')",(t.duty,wire(t)))
    if die:os._exit(73)
    return 'active'

def closure(file,t):
    with tx(file) as d:
        row=d.execute('select token,status from duties where name=?',(t.duty,)).fetchone()
        if row:
            if row!=(wire(t),'closed'):return None
        else:
            d.execute("insert into duties values (?,?,'closed')",(t.duty,wire(t)))
        return ('fenced',wire(t))

def read(file,t):
    with tx(file) as d:
        q=d.execute('select token,status from duties where name=?',(t.duty,)).fetchone()
        return ('active',wire(t)) if q==(wire(t),'active') else None

def return_unused(file,t,proof):
    # A proven never-activated obligation cannot still submit. A volatile
    # observation, silence or the mere application deadline is not a fence.
    if proof!=('fenced',wire(t)):return False
    with tx(file) as d:
        q=d.execute("update slots set state='returned' where name=? and token=? and state='held'",
                    (t.duty,wire(t)))
        return q.rowcount==1

def submit(file,t,proof,source_key,exact):
    if (proof,source_key)!=(('active',wire(t)),t.evidence):return None
    assert exact in (0,1,2)
    with tx(file) as d:
        q=d.execute("update slots set state='submitted' where name=? and token=? and state='held'",
                    (t.duty,wire(t)))
        if not q.rowcount:return None
    # The reservation is spent in its window even when application
    # delivery is lost. No replay in the same aperture is authorized.
    return 'abc'[exact] if t.duty=='A' else 'xyz'[exact]

if __name__=='__main__':
    _,f,which,name,crash=sys.argv
    print(json.dumps((hold if which=='hold' else activate)(f,issue(name),crash=='crash')))
