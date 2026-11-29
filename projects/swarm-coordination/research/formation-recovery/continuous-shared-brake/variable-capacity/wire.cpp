#define main inherited
#include "staged_replay.inc"
#undef main
int main(){
 // Labels use sixteenths of a shared model tick. The timing and
 // trustworthy sign publisher are fixture premises, not inferred by RF.
 for(int profile:{0,1})for(int sign:{0,1})for(int tick:{8,12,16,17,18})
 for(int cap:{5,6})for(bool lost:{false,true}){
   World w(cap);Ref d{unsigned(cap),{},{}};
   std::map<char,std::string> got;
   w.app.callbacks["Base:7"]=[&](auto s,auto,auto,auto msg){
     assert((msg[0]=='D'&&s=="Q")||(msg[0]=='R'&&s=="P"));
     got[msg[0]]=msg;
   };
   auto put=[&](std::string s,std::string msg,double t,bool valid){
      now=t;w.path_available=valid;
      auto e=d.send(s,"Base",msg.size(),t,valid);
      w.b.incomingMsgs.push_back({s,"Base",msg});w.b.DispatchMessages();
      assert(w.b.incomingMsgs.empty()&&got.count(msg.front())==e.second);
   };
   put("Q","D423",0,true);
   put("P",std::string{'R',char('0'+sign)},tick/16.,!lost);
   assert(got.at('D')=="D423");
   std::cout<<profile<<' '<<sign<<' '<<tick<<' '<<cap<<' '<<lost
       <<' '<<(got.count('R')?got.at('R'):"-")<<' '<<got.at('D')<<'\n';
 }
}
