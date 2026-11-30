"""Separate author, installing exactly the revised recognized scope."""
from pathlib import Path
import os,sys
path=Path(sys.argv[1]);new=sys.argv[2]
old,epoch=path.read_text().split()
assert old=="flex" and epoch=="0" and new in ("early-only","tail-only","mid-only")
tmp=path.with_suffix(".next")
with tmp.open("x") as f:
    f.write(new+" 1\n");f.flush();os.fsync(f.fileno())
os.replace(tmp,path)
here=os.open(path.parent,os.O_RDONLY)
try:os.fsync(here)
finally:os.close(here)
