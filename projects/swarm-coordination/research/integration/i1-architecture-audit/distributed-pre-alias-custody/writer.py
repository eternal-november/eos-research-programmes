from pathlib import Path
import sqlite3,sys,json
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/"inputs"))
from coordinator import plant
p,store,s,g=sys.argv[1:]
s,g=map(int,(s,g))
assert s in (0,2,4) and g==s//2
pre=None
for x in sys.stdin:
    tag=x.strip()
    t,k,a,b=plant(p,"observe")
    if tag=="pre":
        assert t==s and k==g and pre is None
        pre=a
        print("ready",flush=True)
    elif tag=="commit":
        assert t==s+1 and k==g and pre is not None and a<=pre
        with sqlite3.connect(store,isolation_level=None) as j:
            j.execute("pragma synchronous=full")
            j.execute("create table w(plant,scope,slot,epoch,did)")
            j.execute("insert into w values('A.0','leading-effect',?,?,?)",(s,g,int(a<pre)))
        print("written",flush=True)
    else:raise ValueError(tag)
