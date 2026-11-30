"""A SQLite source with unrefunded modeled attempt credits and stored exact results."""
import sqlite3,sys,json,os
from contextlib import closing

def go(file,op,args):
    with closing(sqlite3.connect(file,isolation_level=None)) as d:
        d.execute("pragma synchronous=full")
        if op=="start":
            jobs,slots,admitted=json.loads(args[0])
            d.executescript("""create table jobs(o text primary key, value text);
                create table slots(t text primary key);
                create table allowed(o text,turn int,t text,primary key(o,turn,t));
                create table leases(o text,turn int,t text unique,primary key(o,turn));
                create table used(t text primary key,o text,turn int);
                create table results(o text primary key,value text,cut int);
                create table route(current text,cut int,closed int);
                insert into route values('old',1,0);
                create table diagnostic(o text primary key,cut int);
                create table clock(t int);
                insert into clock values(1);""")
            d.executemany("insert into jobs values(?,?)",jobs)
            d.executemany("insert into slots values(?)",[(s,) for s in slots])
            d.executemany("insert into allowed values(?,?,?)",admitted)
            return "ready"
        if op=="diagnostic":
            d.execute("insert into diagnostic values('independent',2)")
            return "paid"
        d.execute("begin immediate")
        if op=="close":
            receipt=json.loads(args[0])
            assert d.execute("select * from route").fetchone()==("old",1,0)
            qualified=set(d.execute("select o,turn,t from allowed"))
            if not (all(tuple(j) in qualified for j in receipt) and
                    len(receipt)==len({(o,c) for o,c,t in receipt})==len({t for o,c,t in receipt})):
                d.rollback();return "incompatible reservation"
            d.executemany("insert into leases values(?,?,?)",receipt)
            d.execute("update route set current='new',cut=2,closed=1")
            d.execute("update clock set t=2")
            d.commit()
            return "closed and rebound"
        if op=="clock":
            cut,=d.execute("select t from clock").fetchone()
            assert len(args)==1 and int(args[0])==cut+1
            d.execute("update clock set t=?",(cut+1,))
            d.commit();return "advanced"
        if op=="submit-fresh":
            if d.execute("select closed from route").fetchone()!=(0,):
                d.rollback();return "new intake closed"
            raise ValueError("only late intake is in this scope")
        if op!="apply":raise ValueError(op)
        o,raw,slot,point=args;cut=int(raw)
        result=d.execute("select value,cut from results where o=?",(o,)).fetchone()
        if result is not None:d.rollback();return ["old receipt",*result]
        if d.execute("select t from clock").fetchone()!=(cut,):
            d.rollback();return "wrong cut"
        if d.execute("select current,closed from route").fetchone()!=("new",1):
            d.rollback();return "no rebind"
        if d.execute("select t from leases where o=? and turn=?",(o,cut)).fetchone()!=(slot,):
            d.rollback();return "no reservation"
        if d.execute("select o from used where t=?",(slot,)).fetchone() is not None:
            d.rollback();return "credit spent"
        d.execute("insert into used values(?,?,?)",(slot,o,cut))
        # Attempt credit is physically/logically nonrefundable in this
        # declared resource law, separate from the effect result.
        d.commit()
        d.execute("begin immediate")
        v,=d.execute("select value from jobs where o=?",(o,)).fetchone()
        d.execute("insert into results values(?,?,?)",(o,v,cut))
        if point=="before":os._exit(83)
        d.commit()
        if point=="after":os._exit(84)
        return ["committed",v,cut]
if __name__=="__main__":
    path,op,*args=sys.argv[1:]
    print(json.dumps(go(path,op,args)))
