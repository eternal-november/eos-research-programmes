"""Bind the same source recovery to a full delivery-and-application floor."""
from pathlib import Path
s=Path("full_floor.py").read_text()
s=s[:s.index("def main():")]
def edit(a,b):
    global s
    if s.count(a)!=1:raise ValueError(a)
    s=s.replace(a,b)
edit("def trial(parent,w):","def trial(parent,w,bound,crash):")
edit("""        plan=policy(seen,int(far),w.cap,w.due)
        assert plan==exact(seen,int(far),w.cap,w.due)""","""        usable=min(expiry[seen],w.due)-bound
        plan=policy(seen,int(far),w.cap,usable) if usable>=2 else 0
        assert plan==exact(seen,int(far),w.cap,usable)""")
edit("    return paid,S,I,tx",'''    applied=effect(parent/"sink",S,expiry[seen],w.due,crash) if S else 0
    return paid,S,applied,I''')
s+=Path("tail_check_body.py").read_text()
Path("check_tail.py").write_text(s)
