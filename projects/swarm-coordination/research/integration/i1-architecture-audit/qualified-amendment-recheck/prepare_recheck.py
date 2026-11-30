"""Produce data adapters from the exact pinned source assay."""
from pathlib import Path
p=Path("audit_factors.py")
s=p.read_text()
for old,new in (
    ("return len(source)","return names,frozenset(source),bags"),
    ("return len(narrow),len(rows)","return names,exact,narrow,rows"),
):
    assert s.count(old)==1
    s=s.replace(old,new)
Path("data_assays.py").write_text(s)
