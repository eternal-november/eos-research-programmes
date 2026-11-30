"""Insert a two-owner handoff test at the source-pinned broker fixture."""
from pathlib import Path
p=Path("rejoin.cpp")
s=p.read_text()
s=s[:s.index("  int os,ss;")]
s=s.replace("assert(argc==4);","assert(argc==7);").replace("const bool late_rebind=std::stoi(argv[3]);",
'''const bool charged_here=std::stoi(argv[3]), lost=std::stoi(argv[4]), load=std::stoi(argv[5]);
  const char message=argv[6][0];
  assert(message=='a'||message=='b'||message=='n');''')
s+=Path("owner_end.cc").read_text()
Path("owners.cpp").write_text(s)
