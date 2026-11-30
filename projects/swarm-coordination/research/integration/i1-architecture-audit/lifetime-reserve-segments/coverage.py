import csv
def read(n):
    with open(n) as f:return list(csv.DictReader(f,delimiter="\t"))
m=read("inventory/census.tsv")
assert len(m)==len({x["id"] for x in m})==110 and {a["architecture_status"] for a in m}=={"open"}
prior={x["id"] for i in range(6) for x in read(f"prior/{i}.tsv")}
new=read("Attachments.tsv")
assert len(prior)==44 and len(new)==1 and new[0]["id"]=="F42" and "F42" not in prior
assert any(x["id"]=="F42" and x["title"]=="Endurance debt accumulates" for x in m)
assert new[0]["grade"]=="partial-probe" and new[0]["checked_scope"] and new[0]["still_open"]
print("45 scoped evidence links, 110 open architecture statuses")
