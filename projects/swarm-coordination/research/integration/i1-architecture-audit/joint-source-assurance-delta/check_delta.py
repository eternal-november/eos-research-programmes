"""Bind new checked scope, without promoting or reinterpreting previous results."""
from pathlib import Path
import csv, importlib.util, subprocess, sys
R=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("prior_matrix",R/"prior/check_matrix.py")
old=importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
old.R=R

def pin():
    paths=set()
    for line in (R/"INPUTS.tsv").read_text().splitlines():
        name,repo,rev,src,digest=line.split("\t")
        p=Path(name)
        assert name not in paths and not p.is_absolute() and '..' not in p.parts
        assert len(rev)==40 and repo and src and old.blob(R/p)==digest
        paths.add(name)

def replay():
    passed={}
    for row in old.table(R/"Cases.tsv"):
        path=R/row["package"]
        out=subprocess.run(["sh",row["script"]],cwd=path,text=True,capture_output=True,check=True).stdout
        assert out==(path/row["expected"]).read_text()
        passed[row["package"]]=out.splitlines()
    assert set(passed)=={"project","cause","forward"}
    return passed

def assemble(routes,before,delta,reports):
    assert len(routes)==110 and all(r["architecture_status"]=="open" for r in routes)
    keys={r["id"] for r in routes}
    groups={}
    for rows in (before,delta):
        for d in rows:
            assert d["id"] in keys and d["id"] not in groups
            assert d["still_open"]
            groups[d["id"]]=d
    for d in delta:
        assert d["disposition"] in {"bounded-match","partial-probe","coupling-probe"}
        assert d["positive_or_obstruction"]
        cites=[(p,int(n)) for p,n in (s.split(":") for s in d["checks"].split(","))]
        assert cites and len(set(cites))==len(cites)
        assert all(p in reports and 1<=n<=len(reports[p]) for p,n in cites)
        if d["id"]=="P05":assert d["disposition"]=="partial-probe"
        if d["id"]=="S16":assert d["disposition"]=="coupling-probe"
    return [{**r,"witness":groups.get(r["id"],{})} for r in routes]

def main():
    pin()
    r=old.inventory()
    b=old.table(R/"prior/Scoped_Dispositions.tsv")
    d=old.table(R/"Disposition_Delta.tsv")
    a=replay()
    complete=assemble(r,b,d,a)
    assert len(b)==17 and len(d)==10 and sum(bool(x["witness"]) for x in complete)==27
    for bad in (d+[d[0]],[{**d[0],"checks":"project:98"},*d[1:]],
                [{**d[0],"still_open":""},*d[1:]],
                [{**q,"disposition":"bounded-match"} if q["id"]=="S16" else q for q in d]):
        try:assemble(r,b,bad,a)
        except AssertionError:continue
        raise AssertionError("unqualified delta passed")
    if len(sys.argv)==2:
        fields=["id","title","inventory_role","primary_seam","architecture_status","attachment","checks","checked_scope","still_open"]
        with open(sys.argv[1],"w",encoding="utf-8",newline="") as dst:
            w=csv.DictWriter(dst,fields,delimiter="\t",extrasaction="ignore",lineterminator="\n")
            w.writeheader()
            for x in complete:
                e=x["witness"]
                w.writerow({**x,"attachment":e.get("disposition","previous-pinned" if e else ""),
                   "checks":e.get("checks",""),
                   "checked_scope":e.get("positive_or_obstruction",e.get("checked_at_this_scope","")),
                   "still_open":e.get("still_open","")})
    print("110 original IDs, 17 previous scoped attachments, 10 fresh scoped attachments, zero architecture promotions.")
    print("Repinned source replays: compound motion/contact, two-mission projection and forward simulation.")
    print("Rejects duplicate rows, missing residual scope, nonexistent witness cuts and promotion of authored dependence.")
if __name__=="__main__":main()
