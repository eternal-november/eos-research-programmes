"""A fence says what the old owner did, not what the receiver charged."""
from escrow import tx,wire
import sqlite3,sys,os,json
def init(file):
    with sqlite3.connect(file) as d:
        d.executescript("create table old (name text primary key,value int,fenced int);"
                        "insert into old values ('named-entry',null,0);")
def old_effect(file,value,die='normal'):
    with tx(file) as d:
        val,sealed=d.execute('select value,fenced from old').fetchone()
        if sealed:return 'fenced'
        if val is not None:
            assert val==value
            return 'same'
        if die=='before': os._exit(71)
        d.execute('update old set value=?',(value,))
    if die=='after':os._exit(73)
    return 'first'
def fence(file):
    with tx(file) as d:
        d.execute('update old set fenced=1')
        value,=d.execute('select value from old').fetchone()
        return ('named-entry','terminal old owner','unsettled' if value is None else 'settled',value)
def successor(file,t,proof):
    if proof!=('named-entry','terminal old owner','unsettled',None):
        return 'missing or resolved'
    # Ticket from current resource owner, and proof from old effect
    # owner, must name the same duty and current certified transition.
    if t.evidence!='named-entry':return 'wrong debt'
    with tx(file) as d:
        if d.execute('select state from slots where name=? and token=?',(t.duty,wire(t))).fetchone()!=('held',):
            return 'no reservation'
        q=d.execute("update slots set state='submitted' where name=? and token=? and state='held'",(t.duty,wire(t)))
        assert q.rowcount==1
        return 'go'
def settle_new(file,t,source_id,value):
    # Invoke only from the authenticated, current receiver callback.
    if source_id!=t.resource:return 'wrong receiver'
    with tx(file) as d:
        c=d.execute('select state from slots where name=? and token=?',(t.duty,wire(t))).fetchone()
        if c!=('submitted',):return 'unbound'
        d.execute('create table if not exists successor_result (identity text primary key, value int)')
        old=d.execute('select value from successor_result where identity=?',(t.evidence,)).fetchone()
        if old is not None:
            assert old==(value,)
            return 'exact prior'
        d.execute('insert into successor_result values (?,?)',(t.evidence,value))
        return 'committed'

if __name__=='__main__':
    _,file,val,die=sys.argv
    print(json.dumps(old_effect(file,int(val),die)))
