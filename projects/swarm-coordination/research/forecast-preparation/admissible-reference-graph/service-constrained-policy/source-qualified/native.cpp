#include "scope.cpp"
#include "enqueue.inc"
#include "bind.inc"
#include "unregister.inc"

int main(int argc,char** argv){
  assert(argc==6);
  int x=std::stoi(argv[1]), cap=std::stoi(argv[2]), drift=std::stoi(argv[3]);
  int rival=std::stoi(argv[4]), stage=std::stoi(argv[5]);
  Fixture f(cap);
  for(std::string n:{"Observer","SpareRx","RefRx","Alternative","SideRx","LoadRx"}){
    auto p=std::make_shared<TeamNode>();p->name=n;
    p->radio=f.w.b.team->at("P")->radio;
    assert(f.w.b.team->emplace(n,p).second);
  }
  assert(f.w.b.Bind("SpareRx","sample:7")&&f.w.b.Bind("Base","old:7"));
  assert(f.w.b.Bind("SideRx","side:7")&&f.w.b.Bind("LoadRx","load:7"));
  assert(f.w.b.Bind("RefRx","route1:7")&&f.w.b.Bind("Alternative","route0:7"));
  int old=0,side=0,sample=0,target=0,load=0;
  std::string settled;
  f.w.app.callbacks["old:7"]=[&](auto src,auto,auto,const auto& p){
    assert(p=="owed"&&old==0);++old;settled=src;};
  f.w.app.callbacks["side:7"]=[&](auto src,auto,auto,const auto& p){
    assert(src=="Far"&&p=="side"&&side==0);++side;};
  f.w.app.callbacks["sample:7"]=[&](auto src,auto,auto,const auto& p){
    assert(p=="?"&&sample==0);++sample;};
  f.w.app.callbacks["load:7"]=[&](auto src,auto,auto,const auto& p){
    assert(src=="Observer"&&p=="busy"&&load==0);++load;};
  auto targetcb=[&](auto src,auto,auto,const auto& p){
    assert(src=="J"&&p=="work"&&target==0);++target;};
  f.w.app.callbacks["route0:7"]=targetcb;
  f.w.app.callbacks["route1:7"]=targetcb;
  const int ref=(x?0:2000);
  auto frame=[&](double t){
    auto z=pins(0,0);
    z.push_back({"Q",{{0}}});z.push_back({"RefRx",{{ref}}});
    z.push_back({"Alternative",{{2000-ref}}});
    z.push_back({"Observer",{{drift==1?2000:0}}});
    z.push_back({"SpareRx",{{drift==2?2000-ref:ref}}});
    for(auto n:{"SideRx","LoadRx"})z.push_back({n,{{drift==1&&std::string(n)=="LoadRx"?2000:0}}});
    f.frame(t,z);
  };
  auto send=[&](std::string src,std::string dst,std::string body){
    f.w.b.OnMessage({src,dst,body});f.w.b.DispatchMessages();
    assert(f.w.b.incomingMsgs.empty());};
  frame(.05);send("Far","side","side");
  frame(.18); if(rival)send("Observer","load","busy");
  frame(.25);
  if(drift==3){
    // Native endpoint can change without changing the logical sample name.
    auto q=f.w.b.team->at("SpareRx");
    assert(f.w.b.Unregister("SpareRx"));
    assert(f.w.b.team->emplace("SpareRx",q).second);
    assert(f.w.b.Bind("Alternative","sample:7"));
    frame(.25);
  }
  // Only predicates are exported, not the path-state bit or absolute poses.
  const auto receiver=f.w.b.endpoints.at("sample:7").front().address;
  auto pos=[&](const auto& n){return f.cache.poses.at(n).Pos().x;};
  const int same_rx=(pos(receiver)==pos("RefRx"));
  const int same_tx=(pos("Observer")==pos("J"));
  const int ready=(f.w.state("Observer").bytes_sent_this_epoch+1<=unsigned(cap));
  std::cout<<receiver<<" "<<same_tx<<" "<<same_rx<<" "<<ready<<std::endl;
  std::string chosen;assert(bool(std::cin>>chosen));
  assert(chosen=="none"||chosen=="P"||chosen=="Q"||chosen=="Observer");
  const auto before=chosen=="none"?0:f.w.state(chosen).bytes_sent_this_epoch;
  if(chosen!="none")send(chosen,"sample","?");
  const auto charged=chosen=="none"?0:f.w.state(chosen).bytes_sent_this_epoch-before;
  std::cout<<charged<<" "<<sample<<" "<<load<<std::endl;
  // Old settlement happens only after an independently committed source
  // owner read. The radio does not infer it from its own sample response.
  std::string owner;assert(bool(std::cin>>owner));assert(owner=="P"||owner=="Q");
  frame(.5);send(owner,"old","owed");
  if(stage>=0){frame(2.5);send("J",stage?"route1":"route0","work");}
  std::cout<<old<<" "<<side<<" "<<target<<" "<<(settled.empty()?"none":settled)
           <<" "<<f.w.state("P").bytes_sent_this_epoch
           <<" "<<f.w.state("Q").bytes_sent_this_epoch
           <<" "<<f.w.state("Observer").bytes_sent_this_epoch<<std::endl;
}
