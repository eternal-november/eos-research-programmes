  // Earlier work's exact datum is known at Q. Permission to post it
  // exists only when the old slot is still owed. The native arrival
  // precedes the separate old writer's conditional commit.
  bool first=false;
  assert(f.w.b.Bind("Far","A:7"));
  f.w.app.callbacks["A:7"]=[&](auto src,auto,auto,const auto& value){
    assert(src=="Q"&&value=="0"&&!first);first=true;
  };
  auto oldpose=pins(900,40);
  oldpose.push_back({"T",{{20}}});
  for(auto q=oldpose.begin();q!=oldpose.end();){
    if(!f.w.b.team->count(q->id))q=oldpose.erase(q);
    else{if(old_loss&&q->id=="Far")q->p.p.x=2000;++q;}
  }
  f.frame(.601,oldpose);
  if(old_pending)f.w.b.OnMessage({"Q","A","0"});
  f.w.b.DispatchMessages();
  std::cout<<first<<" "<<f.w.state("Far").bytes_received_this_epoch
           <<" "<<f.w.state("Q").bytes_sent_this_epoch<<std::endl;
