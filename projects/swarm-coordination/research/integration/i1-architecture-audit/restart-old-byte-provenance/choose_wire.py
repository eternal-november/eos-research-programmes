"""Compile a two-use receive-budget fixture from the exact pinned relay source."""
from pathlib import Path
x=Path("two_relays.cpp").read_text()
def edit(a,b):
    global x
    assert x.count(a)==1,a
    x=x.replace(a,b)
edit('assert(argc==8);','assert(argc==9);')
edit('const bool separate=std::stoi(argv[5]);',
     'const bool separate=std::stoi(argv[5]);\n  const int grant=std::stoi(argv[8]);\n  assert(0<=grant&&grant<=2);')
edit('assert(v==data);got=v;sender=src;', 'assert(v==(grant==2?"c":data));got=v;sender=src;')
edit('if(r1!="-")f.w.b.OnMessage({"P","Base",r1});','if(grant && r1!="-")f.w.b.OnMessage({"P","Base",grant==2?"c":r1});')
edit('if(r2!="-")f.w.b.OnMessage({"J","Base",r2});','if(grant && r2!="-")f.w.b.OnMessage({"J","Base",grant==2?"c":r2});')
Path("radio/choose_wire.cpp").write_text(x)
