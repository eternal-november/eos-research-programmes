"""Add a source-authority cut before and after the portable read."""
from pathlib import Path
import hashlib
p=Path("exercise.py")
b=p.read_bytes()
assert hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==Path("portable_exercise.sha").read_text().strip()
s=b.decode()
def hook(x,y):
    global s
    assert s.count(x)==1
    s=s.replace(x,y)
hook('''            source="C" if self.mode=="old_active" else "P"''','''            if hasattr(self,"before_read"):self.before_read(w,r,t)
            source="C" if self.mode=="old_active" else "P"''')
hook('''            w.advance(t)
            self.cross(t,''','''            if hasattr(self,"after_read"):self.after_read(w,r,t)
            w.advance(t)
            self.cross(t,''')
Path("exercise_hooked.py").write_text(s)
