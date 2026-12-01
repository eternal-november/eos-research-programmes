"""A closed civil source's change and lease order, not a report retrospectively."""
from fractions import Fraction as Q
from pathlib import Path
import sqlite3,json,sys

p=Path('scope.sqlite')
initial=int(sys.argv[1])
limit=Q(sys.argv[2]) # independent owner's latest lawful replacement time
c=sqlite3.connect(p)
with c:
    c.execute('create table if not exists model(phase int, held text, queued int, now text)')
    if c.execute('select count(*) from model').fetchone()==(0,):
        c.execute('insert into model values(?,null,null,?)',(initial,'0'))
    c.execute('create table if not exists trace(kind text, stamp text, value int)')
def rpc(cmd):
    if cmd==['audit']:
        return c.execute('select kind,stamp,value from trace order by rowid').fetchall()
    op,stamp,*args=cmd
    t=Q(stamp)
    with c:
        c.execute('begin immediate')
        phase,until,pending,last=c.execute('select * from model').fetchone()
        assert t>=Q(last)
        c.execute('update model set now=?',(str(t),))
        h=Q(until) if until else None
        if pending is not None and (h is None or t>h):
            assert t<=limit,('independent owner latest use missed',t,limit)
            phase,pending=pending,None
            c.execute('update model set phase=?,queued=null,held=null',(phase,))
            c.execute('insert into trace values("put",?,?)',(str(t),phase))
        if op=='read':
            return phase
        if op=='lease':
            u=Q(args[0])
            if not t<=u<limit or pending is not None or (h is not None and h>=t):
                return [phase,None]
            c.execute('update model set held=?',(str(u),))
            c.execute('insert into trace values("lease",?,?)',(str(u),phase))
            return [phase,str(u)]
        assert op=='replace' and len(args)==1 and t<=limit
        new=args[0]
        if h is not None and t<=h:
            assert pending is None
            c.execute('update model set queued=?',(new,))
            c.execute('insert into trace values("defer",?,?)',(str(t),new))
            return 'defer'
        c.execute('update model set phase=?,queued=null,held=null',(new,))
        c.execute('insert into trace values("put",?,?)',(str(t),new))
        return 'put'
for line in sys.stdin:print(json.dumps(rpc(json.loads(line))),flush=True)
