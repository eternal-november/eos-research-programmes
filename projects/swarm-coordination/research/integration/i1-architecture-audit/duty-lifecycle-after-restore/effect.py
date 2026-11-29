"""Civil selected dynamics. No shared memory or DB with recovering worker."""
import json
import sqlite3
from contextlib import closing
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"inputs"))
from plant import connect
from brake import step
from core import Facts,decide,direct

def run(path,cmd,a):
    with closing(connect(path)) as db:
        if cmd=="start":
            db.executescript("""
              create table motion (p int,f int,g int,k int,gen int);
              insert into motion values(1,0,0,0,1);
              create table book (job text primary key, rev int, owed int,
                frontier int, fence int, keep_read int);
              insert into book values('Q',1,1,1,0,1);
              create table receipts(job text primary key, v text not null);
              create table moves(k int primary key, job text not null, gen int,
                p int, f int, g int, cause text);
            """)
            return "ready"
        db.execute("begin immediate")
        p,f,g,k,gen=db.execute("select * from motion").fetchone()
        rev,owed,cover,fence,read=db.execute("select rev,owed,frontier,fence,keep_read from book where job='Q'").fetchone()
        old=db.execute("select v from receipts where job='Q'").fetchone()
        receipt=tuple(json.loads(old[0])) if old else None
        if cmd=="view":
            # Simulates the unqualified snapshot: no knowledge of current
            # obligation lifecycle or authorized archival reader.
            return [p,f,g,k,gen,cover,fence]
        elif cmd=="truth":
            return [p,f,g,k,gen,rev,owed,list(db.execute("select * from moves")),receipt]
        elif cmd=="replace":
            assert gen==1
            db.execute("update motion set gen=2")
            db.execute("update book set fence=1")
            result="current"
        elif cmd=="cancel":
            assert int(a[0])>=rev
            db.execute("update book set rev=?, owed=0",(int(a[0]),))
            result="effective"
        elif cmd=="retire-read":
            db.execute("update book set keep_read=0")
            result="private"
        elif cmd=="unknown-duty":
            db.execute("update book set owed=null")
            result="unqualified"
        elif cmd=="incomplete":
            db.execute("update book set frontier=0")
            result="partial coverage"
        elif cmd in ("original","recover"):
            assert len(a)==2
            grant=int(a[0])
            if cmd=="original":
                assert gen==1 and rev==1 and owed and receipt is None and grant==gen
                permit="fresh"
            else:
                facts=Facts(receipt,bool(read),None if owed is None else bool(owed),bool(cover),bool(fence),grant==gen)
                permit=(decide if a[1]=="contextual" else direct)(facts)
            result=[permit]
            if permit=="historical":
                result.append(receipt)
            elif permit=="fresh":
                y=step((p,f,g),1,False,True)
                assert y and y[:2]==(0,0)
                db.execute("update motion set p=?,f=?,g=?,k=?",(*y,k+1))
                db.execute("insert into moves values(?,?,?,?,?,?,?)",(k,"Q",gen,*y,cmd))
                exact=[*y,k+1]
                db.execute("insert into receipts values(?,?)",("Q",json.dumps(exact)))
                result.append(exact)
        else:
            raise ValueError(cmd)
        db.commit()
        return result

if __name__=="__main__":
    print(json.dumps(run(sys.argv[1],sys.argv[2],sys.argv[3:])))
