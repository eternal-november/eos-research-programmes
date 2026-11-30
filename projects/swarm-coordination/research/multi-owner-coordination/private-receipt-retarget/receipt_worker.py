"""One independent B-owned receipt writer. Effect of packet reception is not atomic with this DB."""
import os,sqlite3,sys
verb,path,*args=sys.argv[1:]
with sqlite3.connect(path) as db:
    if verb=="init":
        db.executescript("create table grant_edge (bank text primary key, version integer, live integer);"
                         "insert into grant_edge values ('B',1,1),('Private',1,0);"
                         "create table receipt (key text primary key, payload text);")
    elif verb=="rebind":
        db.execute("begin immediate")
        version,live=map(int,args)
        db.execute("update grant_edge set version=?,live=? where bank='Private'",(version,live))
    elif verb=="save":
        bank,version,datum,interrupt=args
        assert datum=="R"
        db.execute("begin immediate")
        v,live=db.execute("select version,live from grant_edge where bank=?",(bank,)).fetchone()
        if not live or int(version)!=v:
            print("denied",flush=True)
        else:
            db.execute("insert or ignore into receipt values ('A:tandem:1',?)",(datum,))
            if interrupt=="before":
                os._exit(71)
            db.commit()
            if interrupt=="after":
                os._exit(72)
            print("durable",flush=True)
    elif verb=="grant":
        print(*db.execute("select version,live from grant_edge where bank=?",(args[0],)).fetchone())
    elif verb=="seen":
        print(int(db.execute("select payload from receipt where key='A:tandem:1'").fetchone()==("R",)))
