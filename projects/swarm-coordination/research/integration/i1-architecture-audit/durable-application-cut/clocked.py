"""Local logical cut and exact receipt share an application transaction."""
from contextlib import closing
import json,os,sys
from terminal import open_db, FIRST,AUDIT,PRINCIPAL
CLOCK="registered-mission-clock"
DEADLINE=6

def db(name):
    d=open_db(name)
    d.execute("create table if not exists clock(seq integer primary key, owner text, lo int, hi int)")
    d.execute("create table if not exists applied(name primary key, cut_ref int, hi int)")
    return d

def publish(name,owner,lo,hi):
    with closing(db(name)) as d:
        d.execute("begin immediate")
        old=d.execute("select lo,hi from clock order by seq desc limit 1").fetchone()
        if owner!=CLOCK or not 0<=lo<=hi or old and (lo<old[0] or hi<old[1]):
            return "clock refused"
        d.execute("insert into clock(owner,lo,hi) values(?,?,?)",(owner,lo,hi))
        d.commit()
        return "installed"

def write(name,who,observed,mode,value,crash):
    with closing(db(name)) as d:
        d.execute("begin immediate")
        duty=d.execute("select occurrence,principal,enabled from audit where name=?", (AUDIT,)).fetchone()
        if not duty or duty[:2]!=(FIRST,who):return "read not authorized"
        old=d.execute("select r.occurrence,r.value,a.hi from result r join applied a using(name) where r.name=?",
                      (AUDIT,)).fetchone()
        if old is not None:return ["replay",*old]
        if not duty[2]:return "write not authorized"
        clock=d.execute("select seq,owner,lo,hi from clock order by seq desc limit 1").fetchone()
        if clock is None or clock[1]!=CLOCK:return "cut unqualified"
        seq,_,lo,hi=clock
        if lo>DEADLINE:return "late"
        if hi>DEADLINE:return "cannot prove deadline"
        if observed!=FIRST:return "wrong occurrence"
        if value not in (0,1) or mode not in ("qualified-gap","qualified-reserve"):return "unqualified"
        i=d.execute("insert into observed(occurrence,mode,value) values(?,?,?)",
                    (observed,mode,value)).lastrowid
        d.execute("insert into result values(?,?,?,?)",(AUDIT,i,FIRST,value))
        d.execute("insert into applied values(?,?,?)",(AUDIT,seq,hi))
        if crash=="before":os._exit(41)
        d.commit()
        if crash=="after":os._exit(42)
        return ["settled",FIRST,value,hi]

if __name__=="__main__":
    op,name,*args=sys.argv[1:]
    if op=="publish":out=publish(name,args[0],int(args[1]),int(args[2]))
    elif op=="write":out=write(name,*args[:3],int(args[3]),args[4])
    else:raise ValueError(op)
    print(json.dumps(out))
