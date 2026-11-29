#define main earlier_baseline
#include "upstream_replay.cpp"
#undef main
#include <iomanip>
int main() {
 unsigned cap; int count;
 while(std::cin>>cap>>count) {
  World w(cap);
  Ref ref{cap,{},{}};
  std::string result;
  w.app.callbacks["Base:7"]=[&](auto src,auto,auto,auto v){
   result=src+":"+v;
  };
  for(int i=0;i<count;++i) {
   unsigned time,good; std::string from,payload;
   assert(bool(std::cin>>time>>good>>from>>payload));
   now=time/8.0;
   w.path_available=good;
   result.clear();
   w.b.incomingMsgs.push_back({from,"Base",payload});
   w.b.DispatchMessages();
   assert(w.b.incomingMsgs.empty());
   auto expected=ref.send(from,"Base",payload.size(),now,good);
   assert((!result.empty())==expected.second);
   assert(w.state(from).bytes_sent_this_epoch==ref.valid(ref.tx[from],now));
   if(expected.second)assert(w.state("Base").bytes_received_this_epoch==ref.valid(ref.rx["Base"],now));
   std::cout<<(result.empty()?"-":result)<<(i+1==count?'\n':' ');
  }
 }
}
