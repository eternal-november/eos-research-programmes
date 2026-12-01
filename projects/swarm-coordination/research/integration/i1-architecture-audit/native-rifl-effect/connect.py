"""Replace only the ordinary dispatch arm in the pinned comparison."""
from pathlib import Path
import hashlib
p=Path("check.py")
b=p.read_bytes()
assert hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==Path("comparison.sha").read_text().strip()
s=b.decode()
s="from comparator import reference\n"+s
begin=s.index("        if direct:\n")
end=s.index("        else:\n            tag=",begin)
s=s[:begin]+"""        if direct:
            result=reference(m,captured,arrived,g,78)
"""+s[end:]
Path("joined.py").write_text(s)
