"""Restartable, snapshot-qualified memoization over the #1005 observer."""
import sqlite3, json, os
from collections import Counter
from uuid import uuid4
from footprint import Source, Shared, Factored

class Indexed(Source):
    def __init__(self,file,new=False):
        if new:
            super().__init__(file)
            self.d.executescript("""
            CREATE TABLE incarnation(id TEXT NOT NULL, low INTEGER NOT NULL);
            CREATE TABLE revisions(key TEXT PRIMARY KEY, seq INTEGER NOT NULL);
            CREATE INDEX revisions_time ON revisions(seq);
            CREATE TRIGGER remember_revision AFTER INSERT ON events BEGIN
              INSERT INTO revisions VALUES(NEW.key, NEW.seq)
                ON CONFLICT(key) DO UPDATE SET seq=excluded.seq;
            END;
            """)
            with self.d: self.d.execute("insert into incarnation values(?,0)",(uuid4().hex,))
        else:
            self.d=sqlite3.connect(file)
            self.n=Counter()
    def identity(self):
        return self.d.execute("select id,low from incarnation").fetchone()
    def change_keys(self,seq):
        rows=self.d.execute("select key from revisions where seq>? order by seq",(seq,)).fetchall()
        self.n["revision_rows"]+=len(rows)
        return [k for k, in rows]
    def revision(self,key):
        self.n["revision_points"]+=1
        row=self.d.execute("select seq from revisions where key=?",(key,)).fetchone()
        return row[0] if row else 0
    def forget(self,through):
        assert self.identity()[1]<=through<=self.latest()
        with self.d:
            removed=self.d.execute("delete from revisions where seq<=?",(through,)).rowcount
            self.d.execute("update incarnation set low=?",(through,))
        self.n["removed_revisions"]+=removed
    def sizes(self):
        return tuple(self.d.execute(f"select count(*) from {t}").fetchone()[0]
                     for t in ("facts","events","revisions"))


def tables(d):
    d.executescript("""
       create table meta(k integer primary key check(k=0),epoch text not null,seq integer not null);
       create table values_at(i integer primary key,value text not null);
       create table watches(i integer not null,key text not null,primary key(i,key));
       create index inverse_watch on watches(key,i);
    """)

def initialize(path,source,count):
    d=sqlite3.connect(path)
    tables(d)
    obs=Shared(source)
    with source.snapshot():
        epoch,_=source.identity()
        obs.seq=source.latest()
        for i in range(count):obs.read_value(i)
        with d:
            d.execute("insert into meta values(0,?,?)",(epoch,obs.seq))
            persist(d,obs,set(range(count)))
    d.close()

def persist(d,obs,works):
    for i in sorted(works):
        obs.count["consumer_value_writes"]+=1
        d.execute("insert or replace into values_at values(?,?)",(i,json.dumps(obs.values[i])))
        obs.count["consumer_deleted_edges"]+=d.execute("delete from watches where i=?",(i,)).rowcount
        keys=obs.forward[i] if isinstance(obs,Shared) else {f"route/{i}",obs.by_task[i]}
        d.executemany("insert into watches values(?,?)",[(i,k) for k in sorted(keys)])
        obs.count["consumer_written_edges"]+=len(keys)

def update(source,path,mode,crash=False):
    d=sqlite3.connect(path)
    d.execute("pragma synchronous=FULL")
    obs=Shared(source) if mode in ("sparse","journal","unsafe") else Factored(source)
    with d:
        d.execute("begin immediate")  # only one rejoining consumer transaction may advance
        old_epoch,seq=d.execute("select epoch,seq from meta").fetchone()
        with source.snapshot():
            epoch,low=source.identity(); head=source.latest()
            keys=None
            if mode!="fresh" and epoch==old_epoch and seq<=head:
                if mode=="journal":
                    rows=source.changes(seq)
                    if rows is not None: keys=sorted({k for _,k in rows})
                elif low<=seq:
                    if mode=="point":
                        reads=list(d.execute("select i,key from watches order by i,key"))
                        obs.count["consumer_read_edges"]+=len(reads)
                        works={i for i,k in reads if source.revision(k)>seq}
                    else:
                        keys=source.change_keys(seq) if mode!="unsafe" else []
            if keys is not None:
                works=set()
                if mode=="indexed_direct":
                    # Conventional exact indexed epoch join, written separately.
                    d.execute("create temp table delta(key text primary key)")
                    d.executemany("insert into delta values(?)",[(k,) for k in keys])
                    obs.count["temp_writes"]+=len(keys)
                    for i, in d.execute("select w.i from delta cross join watches as w indexed by inverse_watch on w.key=delta.key"):
                        obs.count["reverse_edges"]+=1
                        works.add(i)
                    obs.count["reverse_probes"]+=len(keys)
                else:
                    for k in keys:
                        obs.count["reverse_probes"]+=1
                        for i, in d.execute("select i from watches where key=?",(k,)):
                            obs.count["reverse_edges"]+=1
                            works.add(i)
            elif mode!="point" or epoch!=old_epoch or not low<=seq<=head:
                obs.count["fallback"]+=1
                works={i for i, in d.execute("select i from values_at")}
                obs.count["consumer_id_rows"]+=len(works)
            for i in sorted(works):obs.read_value(i)
        persist(d,obs,works)
        d.execute("update meta set epoch=?,seq=?",(epoch,head))
        if crash:os._exit(73)
    d.close()
    return works,obs.count

def value(path,i):
    with sqlite3.connect(path) as d:
        return json.loads(d.execute("select value from values_at where i=?",(i,)).fetchone()[0])

def image(path):
    with sqlite3.connect(path) as d:
        return [list(d.execute(f"select * from {table} order by 1,2")) for table in
                ("meta","values_at","watches")]

if __name__=="__main__":
    import sys
    _,path,db,method,point=sys.argv
    src=Indexed(path)
    if method=="init":
        initialize(db,src,int(point))
    else:
        update(src,db,method,point=="before")
        if point=="after":os._exit(74)
