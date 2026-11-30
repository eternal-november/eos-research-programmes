"""Known local owner; publication urgency and transport are separate."""
from pathlib import Path
import sqlite3,subprocess,sys,json,os

def run(log,operation,*args):
    with sqlite3.connect(log) as x:
        x.execute("begin immediate")
        if operation in ("issue","issue-exit"):
            bound,plant=args
            assert bound in ("0","1")
            x.execute("create table ledger (duty text primary key, promised int, cut int, token text)")
            token="-"
            if bound=="1":
                status,_,at=json.loads(subprocess.check_output([
                    sys.executable,"-B",str(Path(__file__).with_name("closure.py")),plant,"read","old-entry"
                ],text=True))
                assert at==2 and status in ("entered","fenced")
                token={"entered":"e","fenced":"f"}[status]
            x.execute("insert into ledger values ('old-entry',?,?,?)",(int(bound),8,token))
            if operation=="issue-exit":
                assert bound=="1"
                x.commit()
                os._exit(73)
            return token
        assert operation=="audit" and not args
        return x.execute("select duty,promised,cut,token from ledger").fetchone()

if __name__=="__main__":print(json.dumps(run(*sys.argv[1:])))
