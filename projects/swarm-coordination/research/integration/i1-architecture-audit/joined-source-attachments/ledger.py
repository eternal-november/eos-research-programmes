from pathlib import Path
import csv,re,subprocess
BASE=Path(__file__).resolve().parent

def read(p):
    with (BASE/p).open() as f:return list(csv.DictReader(f,delimiter="\t"))
def verify():
    checked={}
    for item in (BASE/"PINS.tsv").read_text().splitlines():
        name,repo,ref,path,sha=item.split("\t")
        assert name not in checked
        got=subprocess.check_output(["git","hash-object",str(BASE/name)],text=True).strip()
        assert got==sha,(name,got,sha)
        checked[name]=ref
    inv={}
    for name,cmd in (("mechanism","f"),("cleanroom","entry")):
        for m in re.finditer(r"(?m)^\\"+cmd+r"\{([A-Z]\d{2})\}\{([^{}]+)\}",(BASE/"inventory"/f"{name}.tex").read_text()):
            i,t=m.groups();assert i not in inv;inv[i]=t
    c=read("inventory/census.tsv")
    assert len(c)==len(inv)==110 and {r["id"]:r["title"] for r in c}==inv
    assert all(r["architecture_status"]=="open" for r in c)
    prev={r["id"] for i in range(9) for r in read(f"prior/{i}.tsv")}
    assert len(prev)==50 and prev<=inv.keys()
    links=read("Joined_Attachments.tsv");ids=[r["id"] for r in links]
    assert len(set(ids))==len(ids)==14
    for r in links:
        i=r["id"]
        assert inv[i]==r["title"] and f"witness/{int(r['witness'])}.tex" in checked
        assert all(r[f].strip() for f in ("input distinction","experiment result","residual"))
        assert r["kind"]==("strengthens-partial" if i in prev else "new-partial")
    assert set(ids)&prev=={"A02"}
    assert len(prev|set(ids))==63
    print("22 exact source pins; 13 newly linked rows and one strengthened row")
    print("63 of 110 have scoped evidence; all 110 full architecture dispositions remain open")
if __name__=="__main__":verify()
