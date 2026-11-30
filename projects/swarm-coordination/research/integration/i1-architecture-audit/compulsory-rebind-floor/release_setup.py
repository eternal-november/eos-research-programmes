"""Add source-owned durable sealing and an actual deadline-scored rebind."""
from pathlib import Path
import sys
def edit(s,a,b):
    if s.count(a)!=1:raise ValueError(a)
    return s.replace(a,b)

def radio():
    s=Path("conditional.cpp").read_text()
    a=s.index("  bind(world3);")
    b=s.index("  unsigned tx=0;",a)
    s=s[:a]+"""  assert(world3==world2 && requested!=3);
"""+s[b:]
    a=s.rindex("\n}")
    s=s[:a]+"""
  int release;assert(bool(std::cin>>release));
  assert(release==2||release==3);
  if(release==3)frame(2.201);
  bind("J");
  assert(f.w.b.endpoints.at("S:7").size()==1 &&
         f.w.b.endpoints.at("S:7").front().address=="J");
  std::cout<<release<<" "<<f.w.b.endpoints.at("S:7").front().address<<std::endl;
}
"""
    Path("release.cpp").write_text(s)

def source():
    p=Path("authority_cascade.py")
    s=p.read_text()
    assert "    if cmd==\"reserve\":" in s
    s=edit(s,"cut,x,receipt_owner):","cut,x,receipt_owner,sink):")
    s=edit(s,'    if cmd=="reserve":','''    if cmd=="release":
        # A cached start or an empty result row is not this certificate.
        with sqlite3.connect(Path(sink).as_uri()+"?mode=ro",uri=True) as witness:
            sealed,t= witness.execute("select sealed,cut from closure").fetchone()
        if not sealed or t!=cut:
            c.rollback();return ["not sealed",route]
        assert route=="J" or queued
        if route!="J":route,epoch="J",epoch+1
        c.execute("update facts set route=?,epoch=?,upto=0,queued=0,last=?",(route,epoch,cut))
        c.commit()
        return [route,epoch,cut]
    if cmd=="reserve":''')
    s=edit(s,'db,cmd,cut,x,receipt_owner=sys.argv[1:]','db,cmd,cut,x,receipt_owner,sink=sys.argv[1:]')
    s=edit(s,'int(x),receipt_owner)))','int(x),receipt_owner,sink)))')
    p.write_text(s)

{"radio":radio,"source":source}[sys.argv[1]]()
