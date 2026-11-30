"""Keep old and side source callbacks; gate a new attempt at each actual simulator cut."""
from pathlib import Path

p=Path("radio/rotate.cpp")
s=p.read_text()
s=s.replace("const bool late_rebind=std::stoi(argv[3]);","const int late_rebind=std::stoi(argv[3]);",1)
at=s.index("  int os,ss;")
end=s.index('  std::cout<<old<<',at)
tail=s[end:].replace('<<held<<std::endl;', '<<held<<" "<<extra<<std::endl;')
s=s[:at]+r'''
  // The independent report has already passed through the stock split path.
  // Run the prior old delivery before offering any new decision.
  frame(1.051);
  f.w.b.OnMessage({"Q","O","v"});
  f.w.b.DispatchMessages();
  assert(old==1&&side==1);
  bool held=false;
  const auto j=f.w.state("J").bytes_received_this_epoch;
  const auto farbytes=f.w.state("Far").bytes_received_this_epoch;
  auto offer=[&](int cut){
    int send,due;std::string attested;
    const auto bindings=f.w.b.endpoints.at("S:7");
    assert(bindings.size()==1);
    const auto actual=bindings.front().address;
    unsigned used=0;
    for(auto [stamp,n]:f.w.state(actual).bytes_received)
      if(stamp>=now-1.)used+=n;
    std::cout<<"ready "<<cut<<" "<<side<<" "<<old<<" "<<used<<std::endl;
    assert(bool(std::cin>>send>>due>>attested));
    assert(send==0||send==cut);
    if(send==0)return;
    // Reject stale route, expired deadline, or consuming-account shortage
    // before actual radio submission. A proposal conveys no entitlement.
    if(cut>due||attested!=actual||second||used+4>(unsigned)cap){
      held=true;return;
    }
    f.w.b.OnMessage({"Base","S","work"});
    f.w.b.DispatchMessages();
  };
  offer(2);
  if(late_rebind){
    // A source-qualified replacement takes S's actual endpoint off
    // its separate receiver after cut 2. O and I are elsewhere.
    assert(!shared);
    auto jkeep=f.w.b.team->at("J");
    assert(f.w.b.Unregister("J"));
    f.w.b.team->emplace("J",jkeep);
    assert(f.w.b.Bind("Far","S:7"));
  }
  frame(2.201);
  int extra=0;
  if(late_rebind==2){
    assert(f.w.b.Bind("Far","R:7"));
    f.w.app.callbacks["R:7"]=[&](auto s,auto,auto,const auto& data){
      assert(s=="Q"&&data=="r");
      ++extra;
    };
    f.w.b.OnMessage({"Q","R","r"});
    f.w.b.DispatchMessages();
    assert(extra==1);
  }
  offer(3);
  assert(f.w.b.incomingMsgs.empty());
'''+tail
(p.parent/"live_rotate.cpp").write_text(s)
