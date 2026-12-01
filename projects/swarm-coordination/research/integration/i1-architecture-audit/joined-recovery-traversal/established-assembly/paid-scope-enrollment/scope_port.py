"""Local durable permit enrollment, issue, receipt and physical-start boundary."""
from contextlib import closing
import sqlite3
import json,sys

ORDER='070c0102'
ACK='61'+ORDER+'01'
FILL='01'
E='45'+ORDER+FILL
V='56'+ORDER+FILL
OLD='56070c010101'

def rpc(c,role,op,vals):
    if role=='issuer':
        if op=='offer':return E
        if op=='heard':
            if vals[0]==['J','P',ACK]:c.execute("update local set ack=1")
            return None
        if op=='rebind':
            c.execute("update local set current=0")
            return None
        if op=='issue':
            # The caller supplies the actual authorized route-writer result,
            # not a simulator flag about whether either local packet arrived.
            route_state,=vals
            current,ack,_=c.execute("select * from local").fetchone()
            if route_state!=[0,1,3,4] or not current:return None
            return '56' if ack else V
    else:
        if op=='enroll':
            f,=vals
            if f==['P','J',E]:
                c.execute("update local set ack=1")
                return ACK
            return None
        if op=='receive':
            f,cut=vals
            # Ingress time is supplied by the simulator's transport tap.
            # A live grant at another transport cut does not meet this duty.
            if cut!='12.875' or not f or f[:2]!=['P','J']:return None
            allow,prepared,done=c.execute('select * from local').fetchone()
            qualified=(f[2]==V or f[2]=='56' and prepared)
            if not allow or not qualified or done:return None
            c.execute("update local set done=1")
            return 'admitted'
        if op=='revoke':
            c.execute("update local set current=0")
            return None
        if op=='start':
            allow,_,done=c.execute('select * from local').fetchone()
            if not allow or done!=1:return 'pending'
            c.execute('update local set done=2')
            return 'started'
    raise AssertionError((role,op,vals))

if __name__=='__main__':
    role=sys.argv[1]
    assert role in ('issuer','entry')
    with closing(sqlite3.connect('local.sqlite')) as c:
        c.execute('create table if not exists local(current integer, ack integer, done integer)')
        with c:
            if c.execute('select count(*) from local').fetchone()==(0,):
                c.execute('insert into local values(1,0,0)')
        for line in sys.stdin:
            op,*vals=json.loads(line)
            with c:
                out=rpc(c,role,op,vals)
            print(json.dumps(out),flush=True)
