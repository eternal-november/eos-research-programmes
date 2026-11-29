"""Finite observer with an exact atomic changed-key journal, including absence."""
from collections import defaultdict,Counter
from contextlib import contextmanager
import json,sqlite3

class Source:
    def __init__(self,file):
        self.d=sqlite3.connect(file)
        self.d.executescript("""
        CREATE TABLE facts(key TEXT PRIMARY KEY, value TEXT NOT NULL);
        CREATE TABLE events(seq INTEGER PRIMARY KEY AUTOINCREMENT,key TEXT NOT NULL);
        CREATE TABLE watermark(floor INTEGER NOT NULL);
        INSERT INTO watermark VALUES(0);
        CREATE TRIGGER new AFTER INSERT ON facts BEGIN
           INSERT INTO events(key) VALUES(NEW.key);
        END;
        CREATE TRIGGER update_value AFTER UPDATE OF value ON facts WHEN OLD.value!=NEW.value BEGIN
           INSERT INTO events(key) VALUES(NEW.key);
        END;
        CREATE TRIGGER removed AFTER DELETE ON facts BEGIN
           INSERT INTO events(key) VALUES(OLD.key);
        END;
        """)
        self.n=Counter()
    def publish(self, *changes):
        with self.d:
            for k,v in changes:
                self.n['write_attempt']+=1
                if v is None:
                    self.d.execute("delete from facts where key=?",(k,))
                else:
                    self.d.execute("insert into facts values(?,?) on conflict(key) do update set value=excluded.value",
                                   (k,json.dumps(v)))
    @contextmanager
    def snapshot(self):
        self.d.execute("begin")
        try: yield
        finally: self.d.rollback()
    def compact(self,through):
        assert self.floor()<=through<=self.latest()
        with self.d:
            self.n["reclaimed"]+=self.d.execute("delete from events where seq<=?",(through,)).rowcount
            self.d.execute("update watermark set floor=?",(through,))
            self.n["checkpoint_write"]+=1
    def floor(self):
        self.n["floor_read"]+=1
        return self.d.execute("select floor from watermark").fetchone()[0]
    def changes(self,seq):
        if seq<self.floor():return None
        got=list(self.d.execute("select seq,key from events where seq>? order by seq",(seq,)))
        self.n['event_read']+=len(got)
        return got
    def latest(self):
        self.n["head_read"]+=1
        return self.d.execute("select max(coalesce((select max(seq) from events),0),floor) from watermark").fetchone()[0]
    def read(self,k):
        v=self.d.execute("select value from facts where key=?",(k,)).fetchone()
        return None if v is None else json.loads(v[0])

def unroll(read, i):
    issuer=read(f"route/{i}")
    if issuer is None:return None
    cue=read(f"cue/{issuer}")
    if cue is None:return None
    return (issuer,cue)

class Shared:
    """Generic instrumented evaluator: every demand records a watch."""
    def __init__(self,raw,omit_absence=False):
        self.source=raw
        self.forward={}
        self.index=defaultdict(set)
        self.values={}
        self.seq=raw.latest()
        self.count=Counter()
        self.omit_absence=omit_absence
    def read_value(self,i):
        self.count['evaluate']+=1
        old=self.forward.get(i,set())
        found=set()
        def read(k):
            self.count['read']+=1
            v=self.source.read(k)
            if not(self.omit_absence and v is None):found.add(k)
            return v
        value=unroll(read,i)
        for k in old-found:
            self.index[k].remove(i);self.count['index_del']+=1
            if not self.index[k]:del self.index[k]
        for k in found-old:
            self.index[k].add(i);self.count['index_add']+=1
        self.forward[i]=found
        self.values[i]=value
    def tick(self):
        with self.source.snapshot():return self.refresh()
    def refresh(self):
        diff=self.source.changes(self.seq)
        if diff is None:
            self.count["reset"]+=1
            self.seq=self.source.latest()
            ids=set(self.values)
            for i in sorted(ids):self.read_value(i)
            return ids
        affected=set()
        for seq,k in diff:
            self.seq=seq
            self.count['index_probe']+=1
            got=self.index.get(k,())
            self.count['read_edges']+=len(got)
            affected.update(got)
        for i in sorted(affected):self.read_value(i)
        return affected

class Factored:
    """Same-interface direct observer with explicit reverse watches."""
    def __init__(self,raw):
        self.source=raw
        self.index=defaultdict(set)
        self.by_task={}
        self.values={}
        self.count=Counter()
        self.seq=raw.latest()
    def read_value(self,i):
        self.count['evaluate']+=1
        key=f"route/{i}"
        agent=self.source.read(key);self.count['read']+=1
        ix=key if agent is None else f"cue/{agent}"
        value=None
        if ix!=key:
            value=self.source.read(ix);self.count['read']+=1
        if i not in self.by_task:
            self.index[key].add(i);self.count['index_add']+=1
        old=self.by_task.get(i,key)
        if old!=ix:
            if old!=key:
                self.index[old].remove(i);self.count['index_del']+=1
                if not self.index[old]:del self.index[old]
            if ix!=key:self.index[ix].add(i);self.count['index_add']+=1
        self.by_task[i]=ix
        self.values[i]=None if value is None else (agent,value)
    def tick(self):
        with self.source.snapshot():return self.refresh()
    def refresh(self):
        events=self.source.changes(self.seq)
        if events is None:
            self.count["reset"]+=1
            self.seq=self.source.latest()
            ids=set(self.values)
            for i in sorted(ids):self.read_value(i)
            return ids
        work=set()
        for seq,k in events:
            self.seq=seq
            names=self.index.get(k,())
            self.count['index_probe']+=1
            self.count['read_edges']+=len(names)
            work.update(names)
        for i in sorted(work):self.read_value(i)
        return work
