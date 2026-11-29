"""Selected formation dynamics live in a separate actuator process/store."""
import sqlite3
import json
import sys
from brake import step
from kernel import State, Context, Content, step as contextual

def connect(path):
    db=sqlite3.connect(path,isolation_level=None)
    db.execute('pragma synchronous=full')
    return db

def get(db):
    return tuple(db.execute('select p,f,g,slot,gen,scope from plant').fetchone())

def apply(db, slot, gen, a, erased, arm, clip=True):
    db.execute('begin immediate')
    p,f,g,t,k,scope=get(db)
    if slot!=t or gen!=k or not (a==0 or (a==1 and scope&2) or (a==-1 and scope&1)):
        db.rollback()
        return ['denied']
    if arm=='core':
        # This is only the authority layer; it does not prove the step
        # correct for the mission. Source-local capability is checked
        # above, and actual mode service is accounted in the ledger.
        _,o=contextual(State(Context(11),Content(1)),('apply',11),slot)
        assert o==('fresh',('closed',slot,11))
    y=step((p,f,g),a,erased,clip)
    if y is None:
        db.rollback()
        return ['denied']
    db.execute('update plant set p=?,f=?,g=?,slot=?',(*y,t+1))
    db.execute('insert into effects values (?,?,?,?)',(slot,gen,a,int(erased)))
    db.commit()
    return [*y,t+1]

def op(path, name, args):
    db=connect(path)
    if name=='start':
        db.executescript("""create table plant (p,f,g,slot,gen,scope);
               insert into plant values (1,1,0,0,0,3);
               create table effects(slot primary key, gen, a, erased);""")
        if args==['side']:
            db.execute('update plant set f=0')
        return 'ready'
    if name=='apply':
        slot,gen,a,e=map(int,args[:4])
        return apply(db,slot,gen,a,e,args[4],args[5:]!=['strict'])
    if name=='observe':
        p,f,g,t,k,scope=get(db)
        # Observer returns a logical contract boundary, not an exact
        # immutable actuator-result record. No effect IDs or gap exported.
        return [t,k,p,f]
    if name=='lease':
        *_,t,k,scope=get(db)
        return [t,k,scope]
    if name=='replace':
        gen,scope=map(int,args)
        assert gen>get(db)[4]
        db.execute('update plant set gen=?,scope=?',(gen,scope))
        return 'replaced'
    if name=='evaluate':
        return [get(db),list(db.execute('select * from effects order by slot'))]
    raise ValueError(name)
if __name__=='__main__':
    print(json.dumps(op(sys.argv[1],sys.argv[2],sys.argv[3:])))
