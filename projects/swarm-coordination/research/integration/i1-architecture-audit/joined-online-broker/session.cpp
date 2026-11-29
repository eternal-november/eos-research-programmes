#define main pinned_earlier_baseline
#include "upstream_replay.cpp"
#undef main
int main(){
  World w(64);
  Ref ref{64,{},{}};
  std::string seen;
  for(std::string dest: {"Base","Q"}){
    w.app.callbacks[dest+":7"]=[&,dest](auto src,auto,auto,auto v){seen=src+":"+dest+":"+v;};
  }
  unsigned t,good,via,prev=0;
  std::string src,dst,payload;
  while(std::cin>>t>>good>>via>>src>>dst>>payload){
    assert(t>=prev); prev=t;
    now=t/8.0;
    w.path_available=good;
    w.uses_breadcrumb=via;
    bool expected=ref.send(src,dst,payload.size(),now,good).second;
    seen.clear();
    w.b.incomingMsgs.push_back({src,dst,payload});
    w.b.DispatchMessages();
    assert(w.b.incomingMsgs.empty());
    assert(expected==!seen.empty());
    assert(w.state(src).bytes_sent_this_epoch==ref.valid(ref.tx[src],now));
    if(expected)assert(w.state(dst).bytes_received_this_epoch==ref.valid(ref.rx[dst],now));
    std::cout<<(seen.empty()?"-":seen)<<std::endl;
  }
}
