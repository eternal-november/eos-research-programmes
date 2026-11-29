#define main inherited
#include "staged_replay.inc"
#undef main
int main(int argc,char** argv) {
 if(argc!=4)return 2;
 unsigned cap=std::stoi(argv[1]);
 std::string claim=argv[2],quality=argv[3];
 World w(cap); Ref r{cap,{},{}};
 std::string deliveredD,deliveredA;
 w.app.callbacks["Base:7"]=[&](auto src,auto,auto,auto v){
  if(v[0]=='D'){assert(src=="Q");deliveredD=v;}
  else {assert(src=="P");deliveredA=v;}
 };
 auto put=[&](std::string src,std::string msg,double t,bool online){
   now=t;w.path_available=online;
   auto expected=r.send(src,"Base",msg.size(),t,online);
   w.b.incomingMsgs.push_back({src,"Base",msg});w.b.DispatchMessages();
   assert(w.b.incomingMsgs.empty());
   assert((msg[0]=='D'?deliveredD:deliveredA)==(expected.second?msg:""));
 };
 put("Q","D423",0,true);
 if(claim!="-")put("P",claim,.25,quality!="erased");
 assert(deliveredD=="D423");
 std::cout<<(deliveredA.empty()?"-":deliveredA)<<" "<<deliveredD<<'\n';
}
