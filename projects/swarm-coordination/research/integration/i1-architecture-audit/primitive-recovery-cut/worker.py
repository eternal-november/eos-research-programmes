"""Source-local committed state; controller only receives the named view."""
import json,sqlite3,sys
from dataclasses import asdict,replace
from contextlib import closing
from native import State,initial,first_rebind,fault,physical,view,pos,S,D
def decode(v):
    d=json.loads(v)
    d['image']=(d['image'][0],tuple(map(tuple,d['image'][1])))
    return State(**d)
def run(path,op,args):
    with closing(sqlite3.connect(path,isolation_level=None)) as db:
        db.execute('pragma synchronous=full')
        db.execute('begin immediate')
        if op=='init':
            db.execute('create table state (body text)')
            db.execute('create table receipt(subject text primary key, phase int, body text)')
            db.execute('create table effects (phase int, command text, before text, after text)')
            db.execute('insert into state values (?)',(json.dumps(asdict(initial())),))
            db.commit()
            return 'ready'
        old=db.execute('select body from state').fetchone()[0]
        s=decode(old)
        if op=='view':
            return view(s,args[0])
        if op=='truth':
            return [asdict(s),list(db.execute('select * from effects')),list(db.execute('select * from receipt order by subject'))]
        if op=='first':
            y=first_rebind(s)
        elif op=='fault':
            y=fault(s,args[0])
        elif op=='stop':
            assert s.phase==4
            y=replace(s,stopped=True)
        elif op=='issue':
            phase,cmd,gen=args
            y=physical(s,cmd,int(gen)) if int(phase)==s.phase else None
            if y is None:
                db.rollback()
                return 'denied'
        else:raise ValueError(op)
        nxt=json.dumps(asdict(y))
        db.execute('update state set body=?',(nxt,))
        db.execute('insert into effects values (?,?,?,?)',(s.phase,op+':'+','.join(args),old,nxt))
        for i,subject,actor in ((1,'S',S),(2,'O',y.owner),(4,'D',D)):
            if y.work&i and not s.work&i:
                db.execute('insert into receipt values (?,?,?)',(subject,s.phase,json.dumps([actor,*pos(y.image,actor)])))
        db.commit()
        return 'applied'
if __name__=='__main__':
    _,p,op,*args=sys.argv
    print(json.dumps(run(p,op,args)))
