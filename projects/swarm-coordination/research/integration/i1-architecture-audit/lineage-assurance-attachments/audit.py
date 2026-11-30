from pathlib import Path
import csv,re,subprocess
root=Path(__file__).resolve().parent

def read(path):
    with (root/path).open() as f:return list(csv.DictReader(f,delimiter="\t"))

for line in (root/"PINS.tsv").read_text().splitlines():
    name,repo,rev,path,sha=line.split("\t")
    assert subprocess.check_output(["git","hash-object",root/"pins"/name],text=True).strip()==sha
main=read("pins/inventory/census.tsv")
IDs={x["id"] for x in main}
assert len(main)==len(IDs)==110 and {x["architecture_status"] for x in main}=={"open"}
def strings(f,p):
    return set(re.findall(p,(root/f).read_text(),re.M))
m=strings("pins/inventory/mechanism.tex",r"^\\f\{([A-Z]\d\d)\}")
c=strings("pins/inventory/cleanroom.tex",r"^\\entry\{([A-Z]\d\d)\}")
assert set(IDs)<=m|c and m|c==IDs
prior=[r["id"] for n in range(4) for r in read(f"pins/prior/{n}.tsv")]
assert len(set(prior))==len(prior)==37
a=read("Attachments.tsv")
new={x["id"] for x in a}
assert new=={"E03","E04","E06","F04","S08"} and not new&set(prior)
assert all(x["checked_scope"] and x["still_open"] and x["grade"] in ("bounded-match","partial-probe") for x in a)
for row in a:
    for id in row["evidence"].split(";"):
        for ext in ("txt","tex"):assert (root/f"pins/studies/pr{id}.{ext}").is_file()
print("110 original IDs and open architecture statuses preserved; 37 prior and 5 new scoped links, zero acceptance promotion")
