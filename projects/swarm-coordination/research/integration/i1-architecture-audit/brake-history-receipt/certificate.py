"""Source-owned query for one named old receipt in the declared fixture."""
import json,sqlite3,sys
from contextlib import closing
from brake import step

def read(path,principal,incarnation,slot,epoch,requested):
    # This is a fixture access gate, not cryptographic authentication.
    with closing(sqlite3.connect(path)) as db:
        row=db.execute('select principal,incarnation,slot,epoch,action from history_scope').fetchone()
        if row!=(principal,incarnation,slot,epoch,requested):return None
        bit=db.execute('select erased from effects where slot=? and gen=? and a=?',
                      (slot,epoch,requested)).fetchone()
        return None if bit is None else bit[0]

def decoded(bit):
    if bit is None:return None
    # The known initial state and old operation identity are fixed here.
    return [*step((1,1,0),1,bool(bit),True),1]
def terminal_gap(path,principal,incarnation):
    with closing(sqlite3.connect(path)) as db:
        permit=db.execute('select principal,incarnation from terminal_scope').fetchone()
        if permit!=(principal,incarnation):return None
        p,f,g,slot=db.execute('select p,f,g,slot from plant').fetchone()
        return g if (p,f,slot)==(0,0,4) else None

if __name__=='__main__':
    if len(sys.argv)==4:
        print(json.dumps(terminal_gap(*sys.argv[1:])))
    else:
        p,principal,incarnation,t,k,a=sys.argv[1:]
        print(json.dumps(read(p,principal,incarnation,*map(int,(t,k,a)))))
