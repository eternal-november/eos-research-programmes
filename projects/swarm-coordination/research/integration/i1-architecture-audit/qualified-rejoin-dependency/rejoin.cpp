#include "scope.cpp"
#include "enqueue.inc"
#include "unregister.inc"
#include "bind.inc"
#include <utility>
int main(int argc,char** argv){
  assert(argc==4);
  const bool late_rebind=std::stoi(argv[3]);
  int cap=std::stoi(argv[1]);bool shared=std::stoi(argv[2]);
  Fixture f(cap);
  auto far=f.w.b.team->at("Far");
  auto diag=std::make_shared<TeamNode>();
  diag->name="T";diag->radio=far->radio;
  f.w.b.team->emplace("T",diag);
  auto snapshot=[&](){
    for(auto endpoint:{"O","S","I"}){
      std::cout<<endpoint<<'=';
      auto x=f.w.b.endpoints.find(std::string(endpoint)+":7");
      int n=0;
      if(x!=f.w.b.endpoints.end())for(const auto& c:x->second)
        if(f.w.b.team->count(c.address))
          std::cout<<(n++?",":"")<<c.address;
      std::cout<<' ';
    }
    std::cout<<std::endl;
  };
  // Ports are fixture-local agreed application names. J and Far are
  // fixed owners with distinct receiver ledgers; no address recycling.
  assert(f.w.b.Bind("P","O:7")&&f.w.b.Bind("Far","S:7")&&f.w.b.Bind("Base","I:7"));
  auto frame=[&](double t){
    auto z=pins(900,40);
    z.push_back({"T",{{20}}});
    for(auto q=z.begin();q!=z.end();){if(!f.w.b.team->count(q->id))q=z.erase(q);else++q;}
    f.frame(t,z);
  };
  int old=0,second=0,side=0;
  f.w.app.callbacks["O:7"]=[&](auto src,auto,auto,const auto& data){
    assert(src=="Q"&&data=="v"&&old==0);old=1;
  };
  f.w.app.callbacks["S:7"]=[&](auto src,auto,auto,const auto& data){
    assert(src=="Base"&&data=="work"&&second==0);second=(now<2)?2:3;
  };
  f.w.app.callbacks["I:7"]=[&](auto src,auto,auto,const auto& data){
    assert(src=="T"&&data=="side"&&side==0);side=1;
  };
  // Source-native effects complete in this order; information about their
  // completion may be delivered separately by the test's observer channel.
  snapshot(); // initial configuration
  assert(f.w.b.Unregister("P")&&f.w.b.Bind("J","O:7"));
  assert(f.w.b.Unregister("Far")); // an unrelated role temporarily has no route
  snapshot(); // first recovery revision, old receipt is still outstanding
  frame(.4);
  f.w.b.OnMessage({"T","I","side"});
  f.w.b.DispatchMessages();
  assert(side==1); // dispatch during Far's actual split
  // Rejoin with the same Far radio object and its prior ledger.
  // Snapshot lineage is correct here because the source executes serially.
  f.w.b.team->emplace("Far",far);
  assert(f.w.b.Bind(shared?"J":"Far","S:7"));
  snapshot(); // second recovery revision, O still outstanding
  int os,ss;std::string believed;assert(bool(std::cin>>os>>ss>>believed));
  assert(os==0||os==2);
  assert(ss==0||ss==2||ss==3);
  if(late_rebind){
    assert(!shared && f.w.b.Unregister("Far"));
    f.w.b.team->emplace("Far",far);
    assert(f.w.b.Bind("J","S:7"));
  }
  // In this serial adapter, the final local check and dispatch are not
  // separated by a registration event. Guard registered resource identity,
  // not merely endpoint name or cached delivery status.
  auto receivers=f.w.b.endpoints.at("S:7");
  assert(receivers.size()==1);
  bool held=ss!=0 && believed!="-" && believed!=receivers.front().address;
  if(held)ss=0;
  frame(1.051);
  if(os==2)f.w.b.OnMessage({"Q","O","v"});
  if(ss==2)f.w.b.OnMessage({"Base","S","work"});
  f.w.b.DispatchMessages();
  const auto j=f.w.state("J").bytes_received_this_epoch;
  const auto farbytes=f.w.state("Far").bytes_received_this_epoch;
  frame(2.201);
  if(ss==3){f.w.b.OnMessage({"Base","S","work"});f.w.b.DispatchMessages();}
  assert(f.w.b.incomingMsgs.empty());
  std::cout<<old<<" "<<second<<" "<<side<<" "<<j<<" "<<farbytes<<" "
           <<f.w.state("Q").bytes_sent_this_epoch<<" "<<f.w.state("Base").bytes_sent_this_epoch
           <<" "<<f.w.state("J").bytes_received_this_epoch<<" "<<held<<std::endl;
}
