"""Count only scoped evidence links and check the exact pinned parent ledger."""
import csv,subprocess,sys
from pathlib import Path
here=Path(__file__).resolve().parent
base=Path(sys.argv[1]).resolve()
prev=subprocess.check_output([sys.executable,"-B",str(base/"ledger.py")],text=True)
assert "63 of 110 have scoped evidence; all 110 full architecture dispositions remain open" in prev
def read(p):
    with p.open() as f:return list(csv.DictReader(f,delimiter="\t"))
inv={r["id"]:r for r in read(base/"inventory/census.tsv")}
known={r["id"] for p in ([base/"Joined_Attachments.tsv"]+list((base/"prior").glob("*.tsv"))) for r in read(p)}
assert len(known)==63 and len(inv)==110
assert all(v["architecture_status"]=="open" for v in inv.values())
rows=read(here/"Attachments.tsv")
assert {r["id"] for r in rows}=={"F15","S12"} and len(rows)==2
assert all(r["id"] not in known and inv[r["id"]]["title"]==r["title"] and r["kind"]=="new-partial"
           and r["distinction"] and r["evidence"] and r["residual"] for r in rows)
print("65 of 110 have scoped evidence links; all 110 full architecture dispositions remain open")
