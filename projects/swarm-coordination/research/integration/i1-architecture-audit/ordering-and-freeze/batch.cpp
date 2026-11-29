#define main old_main
#include "with_enqueue.hpp"
#undef main
#include "on_message.inc"
struct Packet { unsigned t; bool ok; std::string who,payload; };
int main() {
 unsigned cap,count;
 while(std::cin>>cap>>count) {
  std::vector<Packet> in(count);
  for (auto& p:in) assert(bool(std::cin>>p.t>>p.ok>>p.who>>p.payload));
  World w(cap);
  Ref direct{cap,{},{}};
  std::vector<std::string> actual;
  w.app.callbacks["Base:7"]=[&](auto from,auto,auto,auto v){actual.push_back(from+":"+v);};
  for(size_t i=0;i<in.size();) {
   now=in[i].t/8.;
   w.path_available=in[i].ok;
   auto j=i;
   while(j<in.size() && in[j].t==in[i].t){
    const auto &p=in[j++];
    assert(p.ok==w.path_available);
    w.b.OnMessage({p.who,"Base",p.payload});
   }
   assert(w.b.incomingMsgs.size()==j-i);
   actual.clear();
   w.b.DispatchMessages();
   assert(w.b.incomingMsgs.empty());
   size_t seen=0;
   for(;i<j;++i) {
    const auto &p=in[i];
    const auto r=direct.send(p.who,"Base",p.payload.size(),now,p.ok);
    std::string v="-";
    if(r.second){
       v=p.who+":"+p.payload;
       assert(seen<actual.size() && actual[seen++]==v);
    }
    std::cout<<v<<(i+1==in.size()?'\n':' ');
   }
   assert(seen==actual.size());
  }
 }
 // The successful enqueue itself is not delivery and global pose
 // unavailability can leave even correctly ordered traffic pending.
 World w(4);
 now=0;
 w.b.OnMessage({"Q","Base","ss"});
 w.b.OnMessage({"P","Base","aa"});
 assert(w.recv==0);
 w.b.pose_update_f=[](auto){return std::make_tuple(false,Pose{},now);};
 w.b.DispatchMessages();
 assert(w.recv==0&&w.b.incomingMsgs.size()==2);
 w.b.pose_update_f=[](auto){return std::make_tuple(true,Pose{},now);};
 w.b.DispatchMessages();
 assert(w.recv==2&&w.b.incomingMsgs.empty());
}
