"""Add bounded source attachments without changing architecture status."""
import csv, hashlib, re, subprocess, sys
from pathlib import Path

P = Path(__file__).resolve().parent

def table(path):
    with (P/path).open(encoding="utf-8") as f:
        return list(csv.DictReader(f, delimiter="\t"))

def pin():
    declared=set()
    for line in (P/"INPUTS.tsv").read_text().splitlines():
        name,repo,ref,src,sha=line.split("\t")
        p=Path(name)
        assert not p.is_absolute() and ".." not in p.parts and name not in declared
        assert len(ref)==40 and repo and src
        b=(P/p).read_bytes()
        assert hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()==sha
        declared.add(name)

def load_inventory():
    census=table("inventory/census.tsv")
    reg={r["id"]:r for r in census}
    official={}
    for n in ("inventory/mechanism.tex","inventory/cleanroom.tex"):
        s=(P/n).read_text()
        for name,title in re.findall(r"\\(?:f|entry)\{([AEFIPS][0-9]{2})\}\{([^{}]*)\}",s):
            assert name not in official
            official[name]=title
    assert len(census)==len(reg)==len(official)==110
    assert {k:r["title"] for k,r in reg.items()}==official
    assert all(r["architecture_status"]=="open" for r in reg.values())
    return reg

def replay():
    out={}
    for scope in ("native","entrant"):
        root=P/scope
        s=subprocess.check_output(["sh","replay.sh"],cwd=root,text=True)
        assert s==(root/"EXPECTED.txt").read_text()
        out[scope]=s.splitlines()
    assert len(out["native"])==5 and len(out["entrant"])==4
    return out

def qualify(new, prior, reg, out):
    assert len({r["id"] for r in prior})==len(prior)==27
    assert all(r["id"] in reg and r["still_open"] for r in prior)
    old_ids={r["id"] for r in prior}
    seen=set()
    for r in new:
        id=r["id"]
        assert id in reg and id not in old_ids|seen
        seen.add(id)
        assert r["checked_scope"] and r["still_open"]
        grade="partial-probe" if id=="P03" else "bounded-match"
        assert r["disposition"]==grade
        checks=[x.split(":") for x in r["checks"].split(",")]
        assert checks and all(k in out and 1<=int(i)<=len(out[k]) for k,i in checks)
    assert seen=={"F06","F41","F48","I06","P03","S14"}

def main():
    pin()
    reg=load_inventory()
    old=table("prior/Scoped_Dispositions.tsv")+table("prior/Disposition_Delta.tsv")
    new=table("Disposition_Native.tsv")
    out=replay()
    qualify(new,old,reg,out)
    for altered in ([{**r,"disposition":"bounded-match"} if r["id"]=="P03" else r for r in new],
                    [{**new[0],"checks":"native:6"},*new[1:]], new+[new[0]],
                    [{**new[0],"still_open":""},*new[1:]]):
        try:qualify(altered,old,reg,out)
        except AssertionError:continue
        raise AssertionError("unsupported attachment admitted")
    if len(sys.argv)==2:
        old_ids={r["id"]:r for r in old}
        new_ids={r["id"]:r for r in new}
        fields=("id","title","inventory_role","primary_seam","architecture_status",
                "disposition","checks","checked_scope","still_open")
        with open(sys.argv[1],"w",encoding="utf-8",newline="") as f:
            w=csv.DictWriter(f,fields,delimiter="\t",lineterminator="\n",extrasaction="ignore")
            w.writeheader()
            for k,r in reg.items():
                e=new_ids.get(k,old_ids.get(k,{}))
                normalized={**r,**e,"checked_scope":e.get("checked_scope",e.get("checked_at_this_scope",e.get("positive_or_obstruction","")))}
                normalized["architecture_status"]="open"
                w.writerow(normalized)
    print("110 exact inventory IDs/titles; 27 prior attachments preserved, 5 new bounded matches and 1 partial probe, no architecture promotions.")
    print("Two pinned native replays executed: action-dependent occupancy and fence/commit-old ordering.")
    print("Nonexistent cuts, duplicate rows, missed residuals, and treating partial P03 as a full match are rejected.")

if __name__=="__main__":
    main()
