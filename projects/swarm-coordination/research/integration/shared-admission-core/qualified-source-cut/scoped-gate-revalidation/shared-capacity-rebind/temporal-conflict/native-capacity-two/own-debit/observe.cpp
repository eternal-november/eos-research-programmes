// Experiments on shared-capacity evidence in a pinned civil radio fixture.
#define main predecessor_main
#include "upstream_replay.cpp"
#undef main

int main(int argc,char** argv){
  assert(argc==3);
  const unsigned want=std::stoul(argv[1]);
  const std::string mode=argv[2];
  assert(want>=1 && want<=3);
  assert(mode=="blind" || mode=="oracle" || mode=="mark-fit" ||
         mode=="mark-tight" || mode=="unpriced" || mode=="other" ||
         mode=="cue-separated" || mode=="cue-rebound" || mode=="cue-unchecked");
  World w(3);
  for(const auto id:{"A","B","C","D","Warm","Mark","Other","Spill"}){
    auto n=std::make_shared<TeamNode>();
    n->name=id;
    n->radio=w.b.team->at("P")->radio;
    w.b.team->emplace(id,n);
    w.b.endpoints[std::string(id)+":7"]={{id}};
  }
  std::map<std::string,std::pair<std::string,int>> arrivals;
  for(std::string r:{"Base","Spill","Other","Cue"})
    w.app.callbacks[r+":7"]=[&,r](auto src,auto,auto,auto bytes){
      assert(bytes.size()==1 && arrivals.emplace(src,std::make_pair(r,int(now*16))).second);
    };
  auto send=[&](const std::string& who,const std::string& dst,int t) {
    assert(now<=t/16.0);
    now=t/16.0;
    w.b.incomingMsgs.push_back({who,dst,std::string(1,who[0])});
    w.b.DispatchMessages();
    assert(w.b.incomingMsgs.empty());
    assert(!w.state(who).bytes_sent.empty());
  };
  send("Warm","Base",8);
  if(want>=2)send("A","Base",24);
  if(want>=3)send("B","Base",24);
  // An assumed authorized receiver-side adapter at the cut, not a
  // stock remote query. This measurement is only a controller input
  // in the oracle arm; otherwise the encoder sees it as stipulated.
  unsigned live=0;
  for(const auto& [who,v]:arrivals)
    if(v.first=="Base" && 24-v.second<=16)++live;
  assert(live==want);

  if(mode=="mark-fit" && live==1)send("Mark","Base",24);
  if((mode=="mark-tight" || mode=="unpriced") && live>=2)send("Mark","Base",24);
  if(mode=="other" && live<=2)send("Mark","Other",24);
  const bool cue=mode.rfind("cue-",0)==0;
  if(cue){
    // Fixture-supported logical subscription. The endpoint and exact
    // callback payload are the same after a physical receiver rebind.
    w.b.endpoints["Cue:7"]={{"Other"}};
    if(mode!="cue-separated")w.b.endpoints["Cue:7"]={{"Base"}};
    if(live<=2)send("Mark","Cue",24);
  }
  const bool seen=arrivals.count("Mark")>0;
  bool main=(mode=="oracle" && live<=2) ||
            ((mode=="mark-fit" || mode=="unpriced" || mode=="other") && seen);
  if(cue && seen){
    assert(arrivals.at("Mark")==std::make_pair(std::string("Cue"),24));
    // This access to a current physical binding is the proposed local
    // dispatch adapter's assumption, not a stock remote capability.
    main=(mode=="cue-unchecked" || w.b.endpoints.at("Cue:7").front().address!="Base");
  }
  // 'mark-tight' cannot lawfully use main after either result. 'unpriced'
  // deliberately tests the false inference that a delivered marker is free.
  const std::string dest=main?"Base":"Spill";
  send("C",dest,24);
  const bool ok=arrivals.count("C")>0;
  if(want<2)send("A","Base",56);
  if(want<3)send("B","Base",88);
  send("D","Base",152);
  for(const auto id:{"Warm","A","B","D"})assert(arrivals.count(id));
  std::cout<<want<<" "<<mode<<" "<<seen<<" "<<dest<<" "<<ok<<"\n";
}
