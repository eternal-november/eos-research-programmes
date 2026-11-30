"""Evidence-route audit. Does not rerun the source exercises or prove their scope."""
import csv,hashlib,re
from pathlib import Path
P=Path(__file__).resolve().parent
def tsv(name):
    with (P/name).open(encoding="utf-8") as f:
        return list(csv.DictReader(f,delimiter="\t"))
def txt(name):return (P/name).read_text()
def main():
    source_names=set()
    for line in txt("EVIDENCE.tsv").splitlines():
        name,repo,ref,url,blob=line.split("\t")
        assert ref and repo and url and name not in source_names
        p=Path(name)
        assert not p.is_absolute() and ".." not in p.parts
        b=(P/p).read_bytes()
        assert hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()==blob
        source_names.add(name)
    original={}
    for f in ("inventory/mechanism.tex","inventory/cleanroom.tex"):
        for k,title in re.findall(r"\\(?:f|entry)\{([AEFIPS]\d\d)\}\{([^{}]*)\}",txt(f)):
            assert k not in original
            original[k]=title
    rows=tsv("inventory/census.tsv")
    assert len(original)==len(rows)==110
    assert {r["id"]:r["title"] for r in rows}==original
    assert all(r["architecture_status"]=="open" for r in rows)
    older=tsv("prior/Scoped_Dispositions.tsv")+tsv("prior/Disposition_Delta.tsv")+tsv("prior/Disposition_Native.tsv")
    assert len({r["id"] for r in older})==len(older)==33
    assert all(r["id"] in original and r["still_open"] for r in older)
    newer=tsv("Native_Recovery_Attachments.tsv")
    by={r["id"]:r for r in newer}
    assert len(newer)==len(by)==4 and not set(by)&{r["id"] for r in older}
    intended={
        "F28":("bounded-match",["1174:native_cutoff","1175:operative_audit","1176:seek_native"]),
        "F30":("partial-probe",["1177:scope_change","1177:native_restart_both"]),
        "F49":("partial-probe",["1177:scope_change","1177:native_restart_both"]),
        "P08":("partial-probe",["1174:native_cutoff","1176:seek_native"])}
    assert set(by)==set(intended)
    for r,(grade,refs) in intended.items():
        b=by[r]
        assert r in original and grade==b["grade"] and refs==b["evidence"].split(";")
        assert b["checked_scope"] and b["still_open"]
        for ref in refs:
            p="new/"+ref.split(":")[1]+".txt"
            assert p in source_names and txt(p).strip()
    assert "24 delivery breaches" in txt("new/native_cutoff.txt")
    assert "six false charges" in txt("new/operative_audit.txt")
    assert "eight missed seek duties" in txt("new/seek_native.txt")
    assert "two native scopes" in txt("new/native_restart_both.txt")
    assert "cannot authorize" in txt("new/scope_change.txt")
    before=tsv("contract/Initial_Gates.tsv")
    after=tsv("Gate_Readiness.tsv")
    assert len(before)==len(after)==12
    assert [r["gate"] for r in before]==[r["gate"] for r in after]
    for r in after:
        assert r["grade"] in {"partial","development","comparison_open","open"}
        assert r["exact_evidence"] and r["residual"]
    assert set(r["gate"] for r in after if r["grade"]=="open")=={
        "inventory_dispositions","independent_compound_trial","architectural_advancement"}
    assert next(r for r in after if r["gate"]=="strongest_published")["grade"]=="comparison_open"
    assert "\\subsection*{I1. Inventory-wide fault-tolerance stack}" in txt("contract/Swarm_v0_3_1.tex")
    print("Twelve original acceptance gates retained without promotion to acceptance.")
    print("Exact original identifiers and all original architecture statuses retained.")
    print("Thirty-three prior attachments, one new bounded scope match, and three explicitly partial probes.")
    print("Pinned source law and output readback only; this audit does not replace a native replay.")
if __name__=="__main__":main()
