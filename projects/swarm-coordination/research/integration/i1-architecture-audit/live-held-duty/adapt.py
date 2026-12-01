"""Embed guarded settlement in the pinned plant's own effect transaction."""
from pathlib import Path
import hashlib
p=Path("inputs/plant.py")
b=p.read_bytes()
assert hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==Path("plant.sha").read_text().strip()
s=b.decode()
def swap(a,b):
    global s
    assert s.count(a)==1
    s=s.replace(a,b)
swap("arm, clip=True):","arm, clip=True, on_result=None):")
swap("    db.execute('begin immediate')","    if not db.in_transaction:db.execute('begin immediate')")
swap("    db.commit()\n    return [*y,t+1]","    if on_result:on_result(db,[*y,t+1])\n    db.commit()\n    return [*y,t+1]")
Path("inputs/actual.py").write_text(s)
