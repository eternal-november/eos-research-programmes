"""Test-only raw capture; no access to policy decisions or derived verdicts."""
from contextlib import closing
import json,sqlite3

def snapshot(root,label,p):
    with closing(sqlite3.connect(p)) as current:
        current.execute("begin")
        tables={}
        for name in ("plant","effects","Charter","Premise","Renewal","Custody","ActiveLocalClock"):
            if current.execute("select 1 from sqlite_master where type='table' and name=?",(name,)).fetchone():
                tables[name]=list(current.execute(f"select * from {name}"))
    with (root/"raw.jsonl").open("a") as f:
        f.write(json.dumps([label,tables],sort_keys=True)+"\n")

def export(root,raw_bundle,case):
    seen=[json.loads(x) for x in (root/"raw.jsonl").read_text().splitlines()]
    clocks=json.loads((root/"capture.json").read_text())
    rows=[x.split() for x in (root/"wirelog.txt").read_text().splitlines()]
    with raw_bundle.open("a") as f:
        f.write(json.dumps({"case":case,"snapshots":seen,"wire":rows,"clock":clocks},
                           sort_keys=True)+"\n")
