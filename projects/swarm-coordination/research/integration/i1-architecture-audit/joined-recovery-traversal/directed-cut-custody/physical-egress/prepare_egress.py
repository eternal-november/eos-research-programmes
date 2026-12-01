"""Expose the actual pre-egress path to the scorer only, never to the exit actor."""
from pathlib import Path
p=Path('_contact_base.py')
s=p.read_text()
def one(a,b):
    global s
    assert s.count(a)==1,a
    s=s.replace(a,b)
one('        def traverse(path):','        history=[]\n        def traverse(path):')
one("            return len(path)-1","""            if history:
                assert history[-1]==path[0]
                history.extend(path[1:])
            else:history.extend(path)
            return len(path)-1""")
one('report_result=report(r,cuts,root)','report_result=report(r,cuts,root,tuple(history))')
p.write_text(s)
