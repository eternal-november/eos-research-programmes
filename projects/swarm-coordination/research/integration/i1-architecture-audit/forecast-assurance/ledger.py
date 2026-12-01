from pathlib import Path
import csv,re,subprocess
BASE=Path(__file__).resolve().parent

def read(p):
    with (BASE/p).open() as f:return list(csv.DictReader(f,delimiter="\t"))

def verify():
    pinned={}
    for row in (BASE/"PINS.tsv").read_text().splitlines():
        p,repo,ref,source,sha=row.split("\t")
        assert p not in pinned and len(sha)==len(ref)==40
        assert subprocess.check_output(["git","hash-object",str(BASE/p)],text=True).strip()==sha
        pinned[p]=(repo,ref,source)
    inv={}
    for name,cmd in (("mechanism","f"),("cleanroom","entry")):
        for m in re.finditer(r"(?m)^\\"+cmd+r"\{([A-Z]\d{2})\}\{([^{}]+)\}",(BASE/"inventory"/f"{name}.tex").read_text()):
            i,title=m.groups();assert i not in inv;inv[i]=title
    c=read("inventory/census.tsv")
    assert len(c)==len(inv)==110 and {r["id"]:r["title"] for r in c}==inv
    assert all(r["architecture_status"]=="open" for r in c)
    prior_paths=[f"prior/{i}.tsv" for i in range(10)]+["prior/joined.tsv"]
    assert all(p in pinned for p in prior_paths)
    prior={r["id"] for p in prior_paths for r in read(p)}
    assert len(prior)==65 and prior<=inv.keys()
    links=read("Forecast_Attachments.tsv");ids=[r["id"] for r in links]
    assert len(ids)==len(set(ids))==5 and not set(ids)&prior
    for r in links:
        assert inv[r["id"]]==r["title"]
        assert r["kind"]=="new-partial"
        for item in r["witness"].split(";"):
            assert f"witness/{int(item)}.tex" in pinned
        assert all(r[f].strip() for f in ("input distinction","experiment result","residual"))
    assert len(prior|set(ids))==70
    print(f"{len(pinned)} exact pins; 5 new partial links, no row promoted to disposition")
    print("70 of 110 have scoped evidence; all 110 full architecture dispositions remain open")
if __name__=="__main__":verify()
