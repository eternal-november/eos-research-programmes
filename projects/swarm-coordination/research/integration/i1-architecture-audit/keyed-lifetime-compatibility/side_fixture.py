"""Author a declared live side lane on the exact selected RWARE transition."""
from pathlib import Path
import ast
import hashlib
from tempfile import TemporaryDirectory
import sys

PARENT=Path(sys.argv[1]).resolve()
def blob(p):
    b=p.read_bytes()
    return hashlib.sha1(b"blob %d\0"%len(b)+b).hexdigest()

np=PARENT/"native.py"
worker=PARENT/"worker_keyed.py"
assert blob(np)=="54bd4e43d4ab951c7a78e45a1a74e4d2ca2253b5"
assert blob(worker)=="d0047051af3da1d5530b2a31a5d0a8ecbd6ca2d0"
tree=ast.parse(np.read_text());fn=next(x for x in tree.body if isinstance(x,ast.FunctionDef) and x.name=="physical")
physical=ast.get_source_segment(np.read_text(),fn)
assert physical.count("    image=plant.pulse")==1
physical=physical.replace("    image=plant.pulse",'''    if t==4:actions.append((D,A.LEFT))
    if t==5:actions.append((D,A.FORWARD))
    image=plant.pulse''')
assert physical.count("    return replace(st,phase=")==1
physical=physical.replace("    return replace(st,phase=",'''    if t==5 and pos(image,D)==(4,3):work|=8
    return replace(st,phase=''')
ext=worker.read_text()
stub="from native import State,initial,first_rebind,fault,physical,view,pos,S,D"
assert ext.count(stub)==1
new_import= "from native import State,initial,first_rebind,fault,view,pos,S,D\nfrom native import A,W,E,CUT,GATE,plant"
ext=ext.replace(stub,new_import+"\n\n"+physical+"\n")
assert ext.count("(4,'D',D)") ==1
ext=ext.replace("(4,'D',D)", "(4,'D',D),(8,'D2',D)")
# The inherited executable imports the original source bundle even in
# the separate real subprocess that exits at the capture point.
ext=f"import sys\nsys.path.insert(0,{str(PARENT)!r})\n"+ext
home=TemporaryDirectory()
WORKER=Path(home.name)/"worker_side.py"
WORKER.write_text(ext)
ns={"__name__":"declared_side_worker"}
exec(compile(ext,str(WORKER),"exec"),ns)
run=ns["run"]
