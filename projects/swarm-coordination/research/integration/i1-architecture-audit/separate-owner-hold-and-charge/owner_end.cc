  // The authority publisher issued one scoped signal on a pre-negotiated
  // logical channel, not its JSON state or a general signature. Native
  // binding determines whose physical receive ledger pays for that byte.
  const std::string proofbank=charged_here?"Far":"T";
  assert(f.w.b.Bind(proofbank,"H:7"));
  assert(f.w.b.Bind("Far","L:7"));
  char delivered='n';int extra=0;
  f.w.app.callbacks["H:7"]=[&](auto src,auto,auto,const auto& data){
    assert(src=="Q"&&data.size()==1&&data[0]==message);delivered=data[0];
  };
  f.w.app.callbacks["L:7"]=[&](auto src,auto,auto,const auto& data){
    assert(src=="Q"&&data=="l");extra++;
  };
  auto z=pins(900,40);
  z.push_back({"T",{{20}}});
  for(auto q=z.begin();q!=z.end();){if(!f.w.b.team->count(q->id))q=z.erase(q);else++q;}
  if(lost)for(auto& q:z)if(q.id==proofbank)q.p.p.x=2000;
  f.frame(.8,z);
  if(message!='n')f.w.b.OnMessage({"Q","H",std::string(1,message)});
  f.w.b.DispatchMessages();
  std::cout<<delivered<<" "<<f.w.state(proofbank).bytes_received_this_epoch
           <<" "<<f.w.state("Q").bytes_sent_this_epoch<<std::endl;
  int requested,deadline;std::string world2,world3;
  assert(bool(std::cin>>requested>>deadline>>world2>>world3));
  assert(requested==0||requested==2||requested==3);
  std::string actual="Far";
  auto bind=[&](const std::string& truth){
    if(truth==actual)return;
    // Scoped environment transition exported by the independent authority.
    // All tested changes are Far -> J. Keep Far's existing radio account.
    assert(actual=="Far"&&truth=="J");
    assert(f.w.b.Unregister("Far"));
    f.w.b.team->emplace("Far",far);
    assert(f.w.b.Bind("J","S:7"));
    if(f.w.b.endpoints.at("L:7").empty())assert(f.w.b.Bind("Far","L:7"));
    actual=truth;
  };
  auto charge=[&](int cut){
    if(cut!=requested)return 0;
    const bool timely=delivered=='a'||(delivered=='b'&&cut==2);
    if(!timely||actual!="Far")return 1; // missing authority, never a debit
    assert(f.w.b.endpoints.at("S:7").size()==1 &&
           f.w.b.endpoints.at("S:7").front().address==actual);
    unsigned accrued=0;
    for(auto [t,n]:f.w.state(actual).bytes_received)if(t>=now-1.)accrued+=n;
    if(accrued+4>(unsigned)cap)return 2; // capacity changed after planning
    f.w.b.OnMessage({"Base","S","work"});
    f.w.b.DispatchMessages();
    return 0;
  };
  bind(world2);
  frame(1.001);
  if(load){f.w.b.OnMessage({"Q","L","l"});f.w.b.DispatchMessages();}
  assert(extra==int(load));
  frame(1.051);
  f.w.b.OnMessage({"Q","O","v"});
  f.w.b.DispatchMessages();
  int ref=charge(2);
  if(ref==2 && deadline==3 && delivered=='a')requested=3;
  bind(world3);
  frame(2.201);
  ref+=charge(3);
  unsigned tx=0;
  for(auto [t,n]:f.w.state("Base").bytes_sent)tx+=n;
  assert(old==1&&side==1);
  std::cout<<old<<" "<<second<<" "<<side<<" "<<ref<<" "<<tx<<" "<<extra<<std::endl;
}
