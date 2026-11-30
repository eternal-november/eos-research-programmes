"""Separate serialized authority writer for the fixture's one replacement."""
import os,sys
from pathlib import Path
p=Path(sys.argv[1])
scope,epoch=p.read_text().split()
assert scope in ("flex","early-only") and epoch=="0"
tmp=p.with_suffix(".new")
with tmp.open("x") as f:
    f.write("early-only 1\n")
    f.flush();os.fsync(f.fileno())
os.replace(tmp,p)
# A replacement may occur while the plant waits for a pending proposal,
# not after its new authority read in this declared serialized fixture.
descriptor=os.open(p.parent,os.O_RDONLY)
try:os.fsync(descriptor)
finally:os.close(descriptor)
