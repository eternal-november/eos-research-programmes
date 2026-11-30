"""A single-writer durable selector transport over installed policy cursors.

Only successful *interpretation* and recognized observation events are
replayed. This service never calls an actuator. The caller must reconcile
every pending offer with the authoritative effect owner.
"""
from hashlib import sha256
import json,os,sqlite3,sys
from frozen_runtime import Installed,Reject

def canon(value):
    return json.dumps(value,ensure_ascii=False,separators=(",",":"),sort_keys=True)

class Durable:
    def __init__(self,db,bundle):
        self.db=sqlite3.connect(db,isolation_level=None)
        self.db.executescript("""
          create table if not exists boot(hash text primary key);
          create table if not exists accepted(
            ordinal integer primary key, request text unique not null,
            arguments text not null, result text not null);
        """)
        tag=sha256(canon(bundle).encode()).hexdigest()
        self.db.execute("insert or ignore into boot select ? where not exists(select 1 from boot)",(tag,))
        if self.db.execute("select hash from boot").fetchall()!=[(tag,)]:
            raise Reject("installed bundle differs from durable scope")
        self.runtime=Installed(bundle)
        self.opened=set()
        for encoded,known in self.db.execute("select arguments,result from accepted order by ordinal"):
            result=self.apply(json.loads(encoded))
            if canon(result)!=known:
                raise Reject("durable interpreter disagrees with installed image")
    def apply(self,args):
        if args[0]=="open" and len(args)==3 and args[1] in self.opened:
            raise Reject("retired run identifier cannot be reopened")
        out=self.runtime.handle(*args)
        if args[0]=="open":self.opened.add(args[1])
        return out
    def handle(self,key,args,fail=None):
        # Single live selector and durable ordered request namespace.
        # Different producer boots must not recycle semantic occurrence IDs.
        assert isinstance(key,str) and key
        enc=canon(args)
        prev=self.db.execute("select arguments,result from accepted where request=?",(key,)).fetchone()
        if prev is not None:
            if prev[0]!=enc:raise Reject("request identity rebound to different operation")
            return json.loads(prev[1])
        result=self.apply(args)
        if fail=="before":os._exit(73)
        self.db.execute("insert into accepted(request,arguments,result) values(?,?,?)",(key,enc,canon(result)))
        if fail=="after":os._exit(74)
        return result

def main():
    i=Durable(sys.argv[1],json.loads(next(sys.stdin)))
    print(json.dumps(["ready"]),flush=True)
    for line in sys.stdin:
        key,args,*m=json.loads(line)
        try:ans=i.handle(key,args,*m)
        except Reject as e:print(json.dumps(["refused",str(e)]),flush=True)
        else:print(json.dumps(["accepted",ans]),flush=True)

if __name__=="__main__":main()
