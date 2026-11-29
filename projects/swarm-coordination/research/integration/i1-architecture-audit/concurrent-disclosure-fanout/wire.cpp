#define main upstream_main
#include "observed_world.cpp"
#undef main
#include "bind.inc"

int main(){
  int cap,cut,split,rev;
  while(std::cin>>cap>>cut>>split>>rev){
    World w(cap);
    unsigned old=0;
    w.app.callbacks["Base:7"]=[&](auto src,auto,auto,auto v){assert(src=="P"&&v=="D");++old;};
    w.app.callbacks["GRP:7"]=[&](auto src,auto,auto,auto v){assert(src=="P"&&v=="T");};
    if(split&&rev)assert(w.b.Bind("Base","GRP:7"));
    assert(w.b.Bind("Q","GRP:7"));
    if(split&&!rev)assert(w.b.Bind("Base","GRP:7"));
    assert(!w.b.Bind("Q","GRP:7"));
    auto send=[&](int t,std::string dst,std::string val){
      now=t/8.;w.b.incomingMsgs.push_back({"P",dst,val});w.b.DispatchMessages();
      assert(w.b.incomingMsgs.empty());
    };
    send(0,"Base","D");assert(old==1);
    w.b.node.successful.clear();send(cut,"GRP","T");
    for(const auto&r:w.b.node.successful){
      assert(r=="Q"||r=="Base"); bool stamped=false;
      for(auto x:w.state(r).bytes_received)if(x.first==cut/8.)stamped=true;
      assert(stamped);
    }
    std::cout<<old<<' '<<w.state("P").bytes_sent_this_epoch<<' '<<w.b.node.successful.size();
    for(const auto&r:w.b.node.successful)std::cout<<' '<<r;
    std::cout<<'\n';
  }
}
