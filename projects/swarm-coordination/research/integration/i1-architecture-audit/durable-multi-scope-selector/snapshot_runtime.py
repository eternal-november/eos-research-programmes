"""Direct transactional checkpoint comparator: store the current cursor state.

One trusted active driver, same finite images/observations and identity policy.
No log replay, effect dispatch or proof-side access.
"""
from hashlib import sha256
import json,os,sqlite3,sys
from episode import Reject,require,obs
from frozen_runtime import immutable

def packed(x):
    return json.dumps(x,ensure_ascii=False,separators=(",",":"),sort_keys=True)

class Snapshot:
    def __init__(self,path,bundle):
        self.db=sqlite3.connect(path,isolation_level=None)
        self.db.executescript("""
          create table if not exists boot(digest text primary key);
          create table if not exists run(id text primary key, scope text not null,
                        row integer not null, pending integer not null, live integer not null);
          create table if not exists reply(id text primary key, args text not null, value text not null);
        """)
        require(set(bundle)=={"yard","brake"},"bundle names")
        self.table={}
        for k,(s,v) in bundle.items():
            require(sha256(s.encode()).hexdigest()==v,"wrong certified image")
            _,self.table[k]=json.loads(s)
        token=sha256(packed(bundle).encode()).hexdigest()
        self.db.execute("insert or ignore into boot select ? where not exists(select 1 from boot)",(token,))
        require(self.db.execute("select digest from boot").fetchall()==[(token,)],"installed bundle differs from durable scope")
    def apply(self,op,name,*args):
        q=self.db.execute("select scope,row,pending,live from run where id=?",(name,)).fetchone()
        if op=="open":
            scope,=args
            require(q is None and scope in self.table,"invalid opened scope")
            self.db.execute("insert into run values (?,?,0,0,1)",(name,scope))
            return None
        require(q is not None and q[3],"unknown running context")
        scope,row,pending,_=q
        cut,action,edges=self.table[scope][row]
        if op=="act":
            t,=args
            require(type(t) is int and t==cut,"stale or premature cut")
            require(not pending,"already dispatched at this cut")
            self.db.execute("update run set pending=? where id=?",(action!="done",name))
            return action
        if op=="observe":
            t,value=args
            require(pending,"no pending command")
            require(type(t) is int and t==cut+1,"outcome from wrong cut")
            nxt=dict(edges).get(obs(immutable(value)))
            require(nxt is not None,"unqualified observation for current cut")
            self.db.execute("update run set row=?,pending=0 where id=?",(nxt,name))
            return None
        if op=="close":
            require(not args,"invalid close")
            self.db.execute("update run set live=0 where id=?",(name,))
            return None
        raise Reject("unsupported operation")
    def handle(self,key,args,fail=None):
        enc=packed(args)
        self.db.execute("begin immediate")
        try:
            prev=self.db.execute("select args,value from reply where id=?",(key,)).fetchone()
            if prev:
                require(prev[0]==enc,"request identity rebound to different operation")
                out=json.loads(prev[1])
            else:
                out=self.apply(*args)
                self.db.execute("insert into reply values (?,?,?)",(key,enc,packed(out)))
                if fail=="before":os._exit(73)
        except Exception:
            self.db.rollback()
            raise
        self.db.commit()
        if not prev and fail=="after":os._exit(74)
        return out

if __name__=="__main__":
    state=Snapshot(sys.argv[1],json.loads(next(sys.stdin)))
    print(json.dumps(["ready"]),flush=True)
    for line in sys.stdin:
        key,args,*m=json.loads(line)
        try:out=state.handle(key,args,*m)
        except Reject as e:print(json.dumps(["refused",str(e)]),flush=True)
        else:print(json.dumps(["accepted",out]),flush=True)
