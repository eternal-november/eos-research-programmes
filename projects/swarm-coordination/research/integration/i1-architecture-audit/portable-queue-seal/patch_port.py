from pathlib import Path
import sys,hashlib
p=Path(sys.argv[1])/"maze/native_delayed_binding.py"
s=p.read_bytes()
want=Path(__file__).with_name("old_writer.sha").read_text().strip()
assert hashlib.sha1(b"blob "+str(len(s)).encode()+b"\0"+s).hexdigest()==want
text=s.decode()
a="            if installer is not None:\n                stepped=3"
b="""            if installer is not None and hasattr(installer,"query_source"):
                t,got=installer.query_source(W,r,support)
            elif installer is not None:
                stepped=3"""
assert text.count(a)==1
p.write_text(text.replace(a,b))
