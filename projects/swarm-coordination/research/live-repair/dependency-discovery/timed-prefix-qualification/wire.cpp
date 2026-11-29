#define main inherited
#include "staged_replay.inc"
#undef main

int main(){
 for(bool joined:{false,true})for(bool late_available:{false,true})for(bool early_ok:{false,true})
 for(bool fresh_ok:{false,true})for(int cap:{5,6,9})
 for(int policy=0;policy<4;++policy)for(int schedule=0;schedule<3;++schedule)
 for(int seal:{2,3})for(int current=0;current<3;++current){
  // Codes for early pinned manifest and absolute *exclusive* validity cut.
  // Schedule id is an agreed finite alphabet, not a general compact codec.
  if(seal==3&&current!=schedule)continue;
  World w(cap); Ref direct{unsigned(cap),{},{}};
  std::string e,l,d;
  w.app.callbacks["Base:7"]=[&](auto sender,auto,auto,auto payload){
   if(payload[0]=='E'){assert(sender=="P");e=payload;}
   else if(payload[0]=='F'){assert(sender=="P");l=payload;}
   else {assert(sender=="Q"&&payload=="D42");d=payload;}
  };
  auto publish=[&](const std::string& sender,std::string payload,double cut,bool good){
   now=cut;w.path_available=good;
   w.b.incomingMsgs.push_back({sender,"Base",payload});
   auto expect=direct.send(sender,"Base",payload.size(),cut,good);
   w.b.DispatchMessages();
   assert(w.b.incomingMsgs.empty());
   assert(w.state(sender).bytes_sent_this_epoch==direct.valid(direct.tx[sender],cut));
   auto got=(payload[0]=='E'?e:payload[0]=='F'?l:d);
   assert((got==payload)==expect.second);
  };
  auto manifest=std::string{'E',char('0'+schedule),char('0'+seal)};
  auto refresh=std::string{'F',char('0'+current),'2'};
  if(policy!=1&&cap>=6&&(policy!=3||seal==3))publish("P",manifest,0.,early_ok);
  publish("Q","D42",.25,true); // old unrelated duty has reserved first use at this cut
  if(policy!=0&&late_available)publish("P",refresh,.75,fresh_ok&&joined);
  std::cout<<joined<<' '<<late_available<<' '<<early_ok<<' '<<fresh_ok<<' '<<cap<<' '
   <<policy<<' '<<schedule<<' '<<seal<<' '<<current<<' '
   <<(e.empty()?"-":e)<<' '<<(l.empty()?"-":l)<<' '<<(d.empty()?"-":d)<<'\n';
 }
}
