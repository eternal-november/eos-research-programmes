"""Preserve the pinned broker and authority; splice actual old settlement into admission."""
from pathlib import Path
import sys
def edit(s,a,b):
    if s.count(a)!=1:raise ValueError(a)
    return s.replace(a,b)
def radio():
    p=Path("rejoin.cpp")
    s=p.read_text()
    s=s[:s.index("  int os,ss;")]
    s=edit(s,"assert(argc==4);","assert(argc==8);")
    s=edit(s,"const bool late_rebind=std::stoi(argv[3]);",'''const bool charged_here=std::stoi(argv[3]), lost=std::stoi(argv[4]), load=std::stoi(argv[5]);
  const bool old_pending=std::stoi(argv[6]), old_loss=std::stoi(argv[7]);''')
    s+=Path("old_event.cc").read_text()
    later=Path("owner_end.cc").read_text()
    later=edit(later,'''  const std::string proofbank=charged_here?"Far":"T";''','''  char message;assert(bool(std::cin>>message));
  assert(message=='a'||message=='b'||message=='n');
  const std::string proofbank=charged_here?"Far":"T";''')
    # The exported indication reports grant delivery as well as all actual
    # prior debits on the planned physical receiver.
    later=edit(later,'<<f.w.state("Q").bytes_sent_this_epoch<<std::endl;',
                   '<<f.w.state("Q").bytes_sent_this_epoch<<" "<<f.w.state("Far").bytes_received_this_epoch<<std::endl;')
    s+=later
    Path("cascade.cpp").write_text(s)
def authority():
    p=Path("authority.py")
    s=p.read_text()
    s=edit(s,"import sqlite3,sys,json","import sqlite3,sys,json\nfrom exact_old import SCOPE")
    s=edit(s,"def change(db,cmd,cut,x):","def change(db,cmd,cut,x,receipt_owner):")
    s=edit(s,"        upto=x",'''        # Writer's immutable actual receipt is an authority premise.
        # This fixture has one stable and never-revoked historical reader.
        with sqlite3.connect(Path(receipt_owner).as_uri()+"?mode=ro",uri=True) as receipt:
            row=receipt.execute("select result from exact where occ=?",(SCOPE,)).fetchone()
        upto=x if row==(0,) else 0''')
    s=edit(s,"    db,cmd,cut,x=sys.argv[1:]\n    print(json.dumps(change(db,cmd,int(cut),int(x))))","    db,cmd,cut,x,receipt_owner=sys.argv[1:]\n    print(json.dumps(change(db,cmd,int(cut),int(x),receipt_owner)))")
    Path("authority_cascade.py").write_text(s)
{"radio":radio,"authority":authority}[sys.argv[1]]()
