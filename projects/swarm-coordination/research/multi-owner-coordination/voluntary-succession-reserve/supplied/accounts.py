"""One local accounting role: only delivered exact source evidence enters here."""
from pathlib import Path
import json,sys,sqlite3
kind,cap=sys.argv[1:]
cap=int(cap)
c=sqlite3.connect('scope.sqlite')
with c:
    c.executescript('create table a(role text primary key,c integer,state text); insert into a values ("old",4,"held");')
def key(raw):
    try:return bytes.fromhex(raw) if raw else b''
    except ValueError:return b''
def qualified(x,source,kind):
    return len(x)==6 and x[:4]==bytes([kind,source,12,1]) and (
        x[4:]==bytes([1,1]) if kind==4 else x[4]==0 and x[5]==(72 if source==7 else 104))
def transition(r):
    op,*args=r
    if op=='observe-old':
        issuer,sink,raw=args
        x=key(raw)
        if (issuer,sink)!=('C','J'):return None
        if qualified(x,7,4):state='retired'
        elif qualified(x,7,1):state='liability'
        else:return None
        with c:c.execute('update a set state=? where role="old" and state="held"',(state,))
        return state
    if op=='offer':
        # All native funded entrant effect branches pay 4, effort costs 3.
        # The future authorization is issued only after reservation here,
        # not consumed as a default by the source actuator.
        with c:
            rows=c.execute('select role,c,state from a').fetchall()
            if kind=='direct':
                used=sum(v for _,v,s in rows if s in ('held','liability','spent'))
            else:
                used=c.execute('select coalesce(sum(c),0) from a where state!="retired"').fetchone()[0]
            if used+4>cap:return None
            c.execute('insert into a values ("entrant",4,"held")')
            return '56090c010104' # type, source, job, footprint, denomination certificate, fee
    if op=='survey-spent':
        issuer,sink,raw=args;x=key(raw)
        if (issuer,sink)!=('B','J') or not qualified(x,9,1):return False
        with c:
            n=c.execute('update a set state="spent" where role="entrant" and state="held"').rowcount
        return n==1
    if op=='ledger':return list(c.execute('select * from a order by role'))
    raise ValueError('accounting operation')
for s in sys.stdin:print(json.dumps(transition(json.loads(s))),flush=True)
