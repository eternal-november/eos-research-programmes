"""Change only the time at which a scoped conditional offer is charged."""
from pathlib import Path
import sys
def mod(s,a,b):
    if s.count(a)!=1:raise ValueError(a)
    return s.replace(a,b)

def radio():
    s=Path("cascade.cpp").read_text()
    s=mod(s,"assert(argc==8);","assert(argc==9);\n  const bool early=std::stoi(argv[8]);")
    pre,rest=s.split("  // Earlier work's exact datum",1)
    old,rest=rest.split("  // The authority publisher issued",1)
    text,tail=rest.split("  int requested,deadline;",1)
    text="  // The authority publisher issued"+text
    text=mod(text,"  char message;assert(bool(std::cin>>message));",
                "  char message;assert(bool(std::cin>>message));")
    start=text.index("  auto z=pins")
    send=text.index("  f.frame(.8,z);",start)
    lead=text[:start]
    q=text[start:send]
    steps='''  auto sign=[&](double t){
'''+q+'''    f.frame(t,z);
    if(message!='n')f.w.b.OnMessage({"Q","H",std::string(1,message)});
    f.w.b.DispatchMessages();
  };
  if(early)sign(.453);
  else assert(message=='n');
'''
    check='''  char newwire;int guard;
  assert(bool(std::cin>>newwire>>guard));
  if(early){assert(newwire=='n');if(!guard)delivered='n';}
  else{message=newwire;sign(.8);}
  unsigned first_debit=0;
  for(auto [t,n]:f.w.state("Far").bytes_received)
    if(t>=1.501-1.)first_debit+=n;
  unsigned attempts=0;
  for(auto [t,n]:f.w.state("Q").bytes_sent)attempts+=n;
  std::cout<<delivered<<" "<<first_debit<<" "<<attempts<<std::endl;
'''
    tail=mod(tail,"  frame(1.051);","  frame(1.501);")
    Path("conditional.cpp").write_text(pre+lead+steps+"  // Earlier work's exact datum"+old+check+"  int requested,deadline;"+tail)

def authority():
    p=Path("authority_cascade.py")
    s=p.read_text()
    s=mod(s,'    if cmd=="offer":','''    if cmd=="reserve":
        # This is an actual limited hold, not a permission to post.
        assert cut==1 and route=="Far" and not upto and x in (2,3)
        upto=x
    if cmd=="activate":
        assert cut==1 and route=="Far" and upto in (2,3)
        with sqlite3.connect(Path(receipt_owner).as_uri()+"?mode=ro",uri=True) as receipt:
            row=receipt.execute("select result from exact where occ=?",(SCOPE,)).fetchone()
        c.rollback()
        return [route,epoch,upto if row==(0,) else 0]
    if cmd=="offer":''')
    s=mod(s,'    else:assert cmd=="state" and x==0','    else:assert cmd in ("state","reserve")')
    p.write_text(s)
{"radio":radio,"authority":authority}[sys.argv[1]]()
