"""Extend the pinned native fixture with a measured grant leg."""
from pathlib import Path
s=Path("three_relays.cpp").read_text()
def adapt(a,b):
    global s
    assert s.count(a)==1,a
    s=s.replace(a,b)
adapt('assert(argc==6);','assert(argc==7);')
adapt('bool reserve_send=std::stoi(argv[4]);','bool issue=std::stoi(argv[4]), grant_contact=std::stoi(argv[6]);\n bool reserve_send=false;')
adapt('assert(from=="Base"&&x==value);stored[i]=x;', '''assert(from=="Base");
   if(i==2&&x=="g"){reserve_send=true;}
   else{assert(x==value);stored[i]=x;}''')
adapt('auto p=pins(reachable&1?900:2000,reachable&2?40:2000);','''auto gp=pins(900,40);
 for(auto &x:gp)if(x.id=="Far")x.p.p.x=grant_contact?20:2000;
 f.frame(2.001,gp);
 if(issue)f.w.b.OnMessage({"Base","Far","g"});
 f.w.b.DispatchMessages();
 auto fresh=[](const auto& events){
  unsigned n=0;
  for(auto [t,b]:events)if(t>2.0)n+=b;
  return n;
 };
 const auto g_sent=fresh(f.w.state("Base").bytes_sent);
 const auto g_arrive=fresh(f.w.state("Far").bytes_received);
 assert(reserve_send==(g_arrive==1));
 auto p=pins(reachable&1?900:2000,reachable&2?40:2000);''')
adapt('f.frame(2.001,p);','f.frame(2.002,p);')
adapt('<<f.w.state("Base").bytes_received_this_epoch<<"\\n";',
      '<<f.w.state("Base").bytes_received_this_epoch<<" "<<g_sent<<" "<<g_arrive<<"\\n";')
Path("radio/charged.cpp").write_text(s)
