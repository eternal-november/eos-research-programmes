"""Read back only scoped links; never promote the architecture census."""
import csv
def read(n): 
    with open(n) as f:return list(csv.DictReader(f,delimiter="\t"))
m=read("inventory/census.tsv")
assert len(m)==len({a["id"] for a in m})==110
assert {x["architecture_status"] for x in m}=={"open"}
old=[a["id"] for i in range(5) for a in read(f"prior/{i}.tsv")]
assert len(old)==len(set(old))==42
new=read("Attachments.tsv")
assert {a["id"] for a in new}=={"F39","S15"} and len(new)==2
for a in new:
    assert a["id"] not in old and a["id"] in {b["id"] for b in m}
    assert a["grade"]=="partial-probe" and a["checked_scope"] and a["still_open"]
print("42 prior + 2 scoped links of 110 pinned entries; 0 architecture admissions")
