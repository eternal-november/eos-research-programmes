#include "scope.cpp"
#include "enqueue.inc"
int main(int argc,char** argv){
  assert(argc==8);
  int g=std::stoi(argv[1]), x=std::stoi(argv[2]), cap=std::stoi(argv[3]);
  int mode=std::stoi(argv[4]), d=std::stoi(argv[5]);
  std::string policy=argv[6];int staged=std::stoi(argv[7]);
  assert((g==0||g==1)&&(x==0||x==1)&&(cap==4||cap==5));
  Fixture f(cap);
  auto add=[&](std::string n){
    auto p=std::make_shared<TeamNode>();
    p->name=n;p->radio=f.w.b.team->at("P")->radio;
    assert(f.w.b.team->emplace(n,p).second);
  };
  for(auto n:{"T","L","R"})add(n);
  for(auto n:{"T","L","R","J"})f.w.b.endpoints[std::string(n)+":7"]={{n}};
  std::string roster[2]={"P","Q"};
  int marker=-1,probe=0,old=0,side=0,target=0;
  int sample_pose=x?0:2000;
  auto frame=[&](double t){
    auto z=pins(0,0);
    z.push_back({"T",{{sample_pose}}});z.push_back({"L",{{x==0?0:2000}}});
    z.push_back({"R",{{x==1?0:2000}}});z.push_back({"Q",{{0}}});
    f.frame(t,z);
  };
  // Suppress only the calibration link's received indication in this arm.
  // A negative result is admitted only when its instrumentation is qualified.
  if(mode==3||mode==5)sample_pose=2000;
  f.w.app.callbacks["J:7"]=[&](auto src,auto,auto,const auto&p){
    if(src=="Far"&&p=="side")++side;
  };
  f.w.app.callbacks["T:7"]=[&](auto src,auto,auto,const auto&p){
    if(src=="J"&&(p=="0"||p=="1")&&now<=.2)marker=p[0]-'0';
    if((src=="P"||src=="Q")&&p=="?"&&now<=.3)++probe;
  };
  // J delivers the association cue via its own sender link to T. It is
  // posed at T for that send. The two specimen senders remain at 0.
  f.w.app.callbacks["Base:7"]=[&](auto src,auto,auto,const auto&p){
    if((src=="P"||src=="Q")&&p=="owed"&&now<=.6)++old;
  };
  auto send=[&](std::string src,std::string dst,std::string data){
    f.w.b.OnMessage({src,dst,data});f.w.b.DispatchMessages();
    assert(f.w.b.incomingMsgs.empty());
  };
  frame(.05);
  send("Far","J","side");
  if(mode!=1){
    frame(mode==2?.21:.125);
    auto slots=pins(0,0);
    slots.push_back({"T",{{sample_pose}}});slots.push_back({"Q",{{0}}});
    slots.push_back({"J",{{sample_pose}}});slots.push_back({"L",{{0}}});slots.push_back({"R",{{0}}});
    f.frame(now,slots);
    send("J","T",std::to_string(g));
  }
  const int current=(mode==4||mode==5)?1-g:g;
  int chosen=-1;
  if(policy=="fixed")chosen=d;
  if(policy=="causal"&&marker!=-1)chosen=1-marker;
  if(policy=="guard"&&marker!=-1&&marker==current)chosen=1-marker;
  if(policy=="hold"&&mode!=6&&marker==current)chosen=1-marker;
  assert(policy=="none"||policy=="fixed"||policy=="causal"||policy=="guard"||policy=="hold");
  frame(.25);
  if(chosen!=-1)send(roster[chosen],"T","?");
  unsigned probe_debit=(chosen==-1)?0:f.w.state(roster[chosen]).bytes_sent_this_epoch;
  frame(.5);send(roster[mode==6?1-current:current],"Base","owed");
  auto p=f.w.state("P").bytes_sent_this_epoch;
  auto q=f.w.state("Q").bytes_sent_this_epoch;
  if(staged>=0){
    // Fresh deployment window, fixed stage independent of the current x.
    frame(2.5);
    f.w.app.callbacks[staged==0?"L:7":"R:7"]=
      [&](auto src,auto,auto,const auto& s){if(src=="J"&&s=="work")++target;};
    send("J",staged==0?"L":"R","work");
  }
  const int qualified=(chosen!=-1&&(mode!=3&&mode!=5)&&probe_debit==1);
  std::cout<<marker<<" "<<chosen<<" "<<probe<<" "<<old<<" "<<side<<" "<<target
           <<" "<<p<<" "<<q<<" "<<probe_debit<<" "<<qualified<<"\n";
}
