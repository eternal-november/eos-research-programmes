"""Separate worker cache under actual SQLite backup/restore and OS exit."""
from pathlib import Path
import os,sqlite3,subprocess,json,sys
here=Path(__file__).resolve().parent

def run(local,effect,cmd,args):
    if cmd=="init":
        with sqlite3.connect(local) as db:
            db.execute("create table view (job text primary key, old_rev int, old_owed int)")
            db.execute("insert into view values('Q',1,1)")
        return "initialized"
    with sqlite3.connect(local) as db:
        assert db.execute("select * from view").fetchall()==[("Q",1,1)]
    if cmd=="pre-effect-lost":
        os._exit(73)
    grant,arm=args
    op="original" if cmd=="initial-lost" else "recover"
    r=json.loads(subprocess.check_output([sys.executable,"-B",str(here/"effect.py"),
                  str(effect),op,grant,arm],text=True))
    if cmd=="initial-lost":
        assert r[0]=="fresh"
        os._exit(73)
    return r

if __name__=="__main__":
    print(json.dumps(run(sys.argv[1],sys.argv[2],sys.argv[3],sys.argv[4:])))
