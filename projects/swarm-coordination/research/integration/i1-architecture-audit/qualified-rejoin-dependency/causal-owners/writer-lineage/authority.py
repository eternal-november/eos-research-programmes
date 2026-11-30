"""Bounded SQLite authority sources: publication and write fence share a commit."""
import json,os,sqlite3,sys
from pathlib import Path

def read(path,seq):
    with sqlite3.connect(Path(path).absolute().as_uri()+"?mode=ro",uri=True) as x:
        row=x.execute("select payload from journal where seq=?",(seq,)).fetchone()
        return json.loads(row[0]) if row else None

def run(path,op,*args):
    with sqlite3.connect(path,isolation_level=None) as d:
        d.execute("pragma synchronous=full")
        if op=="start":
            writer,key,where,closed=args
            d.executescript("""create table state(writer text, key text, resource text,
              seq integer, closed integer, successor text);
              create table journal(seq integer primary key,payload text);""")
            d.execute("insert into state values (?,?,?,0,?,'')",(writer,key,where,int(closed)))
            return "ready"
        if op=="read":return read(path,int(args[0]))
        d.execute("begin immediate")
        writer,key,where,n,closed,successor=d.execute("select * from state").fetchone()
        if op=="head":
            d.rollback();return [writer,n]
        if op=="attempt":
            d.rollback()
            return "closed" if closed else ["active",where]
        if op in ("change","seal","rejoin") and closed:
            d.rollback();return "closed"
        own=[[writer,n]] if n else []
        previous=[writer,n] if n else None
        phase="normal"
        rank=n+1
        ranked=[[key,rank-1]] if n else []
        after=where
        if op=="change":
            (after,)=args
            assert (writer,key,where,n,after) in {("A","O","P",0,"J"),("B","S","Far",0,"")}
        elif op=="seal":
            next_writer,phase=args
            assert (writer,key,where,n)==("A","O","J",1) and next_writer=="C"
            closed=1;successor=next_writer
        elif op=="take":
            old,=args
            assert key=="O" and n==0 and closed
            seal=read(old,2)
            if seal is None or seal[:3]!=["A",2,"O"] or seal[7]!="seal" or seal[8]!=writer:
                d.rollback();return "no qualified named fence"
            assert seal[3:5]==["J","J"]
            own=[["A",2]];previous=["A",2]
            rank=seal[9]+1
            ranked=[["O",seal[9]]]
            where,after="J","Far";closed=0
        elif op=="rejoin":
            old,after=args
            assert (writer,key,where,n)==("B","S","",1) and after in ("J","Far")
            take=read(old,1)
            if take is None or take[:3]!=["C",1,"O"] or take[7]!="take":
                d.rollback();return "no qualified new owner"
            own.append(["C",1])
            ranked.append(["O",take[9]])
        else:raise ValueError(op)
        record=[writer,n+1,key,where,after,own,previous,op,successor,rank,ranked]
        d.execute("update state set resource=?, seq=?, closed=?, successor=?",(after,n+1,closed,successor))
        d.execute("insert into journal values (?,?)",(n+1,json.dumps(record)))
        if phase=="before":os._exit(73)
        d.commit()
        if phase=="after":os._exit(74)
        return record

if __name__=="__main__":print(json.dumps(run(*sys.argv[1:])))
