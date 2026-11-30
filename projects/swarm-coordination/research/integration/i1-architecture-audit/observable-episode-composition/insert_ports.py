"""Replace only proof-side online search in source-pinned native fixture drivers."""
import sys
from pathlib import Path
def edit(s,a,b):
    if s.count(a)!=1:raise ValueError(a)
    return s.replace(a,b)
def warehouse():
    s=Path("consume_warehouse.py").read_text()
    a=s.index("    k,_=bind(cap,local)");b=s.index("    actual=hardware",a)
    s=s[:a]+'    assert cap==5 and not local and force is None\n    cursor=installed()\n'+s[b:]
    a=s.index('        assert choose(belief)==');b=s.index('        o=move',a)
    s=s[:a]+'        a=cursor.action(cut)\n'+s[b:]
    a=s.index('        belief=next(');b=s.index('            assert side',a)
    s=s[:a]+'        cursor.cross(cut+1,(selfview,seen))\n        if cut==4:\n'+s[b:]
    Path("consume_installed.py").write_text(s)
def brake():
    s=Path("edge.py").read_text()
    a=s.index("    k = bind(True)");b=s.index("    n = {",a)
    s=s[:a]+'''    cursor = installed()
    with closing(open_db(sink)) as d:
        terminal_query = bool(d.execute("select enabled from audit where name=?", (AUDIT,)).fetchone())
'''+s[b:]
    s=edit(s,"        a = choose(belief)[0]","        a = cursor.action(phase)")
    s=edit(s,"        belief = advance(a,view)","        cursor.cross(phase+1,view)")
    s=edit(s,'    decision = choose(belief)[0]', '    decision = cursor.action(6)')
    Path("edge_installed.py").write_text(s)
{"warehouse":warehouse,"brake":brake}[sys.argv[1]]()
