"""Install only actual source observations into the shared dispatcher."""
from pathlib import Path
def edit(s,a,b):
    if s.count(a)!=1:raise ValueError(a)
    return s.replace(a,b)

def yard():
    p=Path("yard/check_tail.py")
    s=p.read_text()
    s=edit(s,"        plan=policy(seen,int(far),w.cap,usable) if usable>=2 else 0",
           "        plan=selected(seen,int(far),w.cap,w.due,bound)")
    s=edit(s,"    return paid,S,applied,I",
           "    completed(bool(paid),S,applied,bool(I))\n    return paid,S,applied,I")
    # The frozen image covers only the admitted crash bound; #1157's two
    # unreserved trace controls are separately retained, never treated as live.
    a=s.index("        for i,w in enumerate((Config")
    b=s.index('    print("Fixed source:',a)
    s=s[:a]+s[b:]
    Path("yard/thru_dispatch.py").write_text(s)

def brake():
    p=Path("braking/check_install.py")
    s=p.read_text()
    s=edit(s,'{"warehouse":warehouse,"brake":brake}[sys.argv[1]]()','')
    p.write_text(s)
if __name__=="__main__":
    yard();brake()
