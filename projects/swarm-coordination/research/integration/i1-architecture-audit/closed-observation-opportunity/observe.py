"""Separate authorized test on durable stock receipt; no evaluator truth."""
from contextlib import closing
from pathlib import Path
import sqlite3,sys,json,os
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/"inputs"))
from worker_keyed import run

if __name__=="__main__":
    db,cut,crash=sys.argv[1:]
    if crash=="1":os._exit(85)
    with closing(sqlite3.connect(db)) as c:
        assert c.execute("select from_cut,until_cut from probe_permit where name='old-O'").fetchone()==(2,3)
        assert 2<=int(cut)<=3
    rc=run(db,"key",[])
    assert rc in ([],[1,[0,2,2]])
    print(json.dumps({"notice":not bool(rc)}))
