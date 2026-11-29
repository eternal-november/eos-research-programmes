from pathlib import Path
from contextlib import closing
import json,os,sqlite3,sys
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/"inputs"))
from coordinator import plant

# These trusted principals and the source-to-object binding are fixture
# assumptions, not cryptographic identities or an interface on stock robots.
OLD=("brakes/A.0","first-pulse",0,0,1)
def run(p,db,op,who,args):
    with closing(sqlite3.connect(db,isolation_level=None)) as d:
        d.execute("pragma synchronous=full")
        d.execute("create table if not exists own(scope primary key, bit int)")
        if op=="capture":
            if who!="source-observer" or tuple(args)!=("first",):return None
            t,k,a,b=plant(p,"observe")
            if (t,k,b)!=(1,0,1) or a not in (0,1):return None
            # An observation could be made and lost before any durable evidence.
            if os.environ.get("CRASH_BEFORE_STORE")=="1":os._exit(69)
            d.execute("insert or ignore into own values(?,?)",(json.dumps(OLD),a))
            got=d.execute("select bit from own where scope=?",(json.dumps(OLD),)).fetchone()
            assert got==(a,)
            return a
        if op=="read":
            if who!="local-reader" or json.loads(args[0])!=list(OLD):return None
            g=d.execute("select bit from own where scope=?",(json.dumps(OLD),)).fetchone()
            return None if g is None else g[0]
        raise ValueError(op)

if __name__=="__main__":
    p,d,op,who,*args=sys.argv[1:]
    print(json.dumps(run(p,d,op,who,args)))
