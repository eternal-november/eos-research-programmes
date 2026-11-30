"""Two separate processes own their own readiness and read only own notices."""
import sqlite3,sys,json
from pathlib import Path
def init(path,ready,hold,common):
    # A local voluntary grant. Once held, withdrawal does not erase it in
    # this authored lease model. The other actor's file is never read.
    with sqlite3.connect(path) as c:
        c.execute("create table local(ready int,held int,preconfirmed_peer int)")
        c.execute("insert into local values (?,?,?)",(ready,hold,common))

def query(path):
    with sqlite3.connect(path) as c:
        return c.execute("select * from local").fetchone()

def withdraw(path):
    with sqlite3.connect(path) as c:
        c.execute("begin immediate")
        a,b,_=c.execute("select * from local").fetchone()
        if a and b:return "held"
        c.execute("update local set ready=0")
        return "withdrawn"

def daemon(path):
    seen=False
    acknowledged=False
    for line in sys.stdin:
        cmd,=json.loads(line)
        a,b,pre=query(path)
        if cmd=="status":out=str(int(bool(a)) + 2*int(seen))
        elif cmd.startswith("status-"):
            z=int(cmd[-1]); seen=seen or bool(z&1); acknowledged=acknowledged or bool(z&2);out="read"
        elif cmd=="retry":out="R" if a and not acknowledged else "-"
        elif cmd=="emit":out="R" if a else "-"
        elif cmd=="seen-R":
            seen=True;out="read"
        elif cmd=="act":out="brake" if a and (seen or pre) else "coast"
        else:raise ValueError(cmd)
        print(json.dumps(out),flush=True)

if __name__=="__main__":
    verb,name,*args=sys.argv[1:]
    if verb=="init":init(name,*map(int,args))
    elif verb=="withdraw":print(withdraw(name))
    else:
        assert verb=="act-source";daemon(name)
