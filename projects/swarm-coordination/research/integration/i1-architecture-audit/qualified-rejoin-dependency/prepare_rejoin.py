"""Extract matching benign lifecycle operations from the pinned broker."""
from pathlib import Path
p=Path("replay.cpp")
s=p.read_text()
anchor=" bool Unregister(const std::string&);"
assert s.count(anchor)==1
p.write_text(s.replace(anchor,anchor+"\n bool Bind(const std::string&,const std::string&);"))
src=Path("src1").read_text()
i=src.index("bool Broker::Bind(")
j=src.index("\n}",i)+2
Path("bind.inc").write_text(src[:src.index("*/")+2]+"\n"+src[i:j]+"\n")
