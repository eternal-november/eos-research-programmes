#define main previous
#include "staged_replay.inc"
#undef main

int main() {
 // Civilization fixture: calibrate the receiving orientation before staging
 // a rescue-report receiver. Law index is never given to the controller.
 for(int b:{0,1})for(int c:{0,1})for(int t:{0,1})
 for(int edge:{0,1,2})for(int dither:{0,1})for(int cap:{6,8})
 for(bool reserved:{false,true})for(bool cut:{false,true}){
   World w(cap);Ref ref{unsigned(cap),{},{}};
   auto remote=std::make_shared<TeamNode>(*w.b.team->at("Base"));
   remote->name="Lab";w.b.team->emplace("Lab",remote);
   w.b.endpoints["Lab:7"].push_back({"Lab"});
   std::map<char,std::string> got;
   for (auto addr:{"Base","Lab"})
     w.app.callbacks[std::string(addr)+":7"]=[&](auto sender,auto dest,auto port,auto payload){
       assert(port==7);
       assert(!got.count(payload[0]));
       got[payload[0]]=payload;
     };
   auto send=[&](std::string src,std::string dst,std::string body,double at,bool usable){
     now=at;w.path_available=usable;
     w.b.incomingMsgs.push_back({src,dst,body});
     auto expected=ref.send(src,dst,body.size(),at,usable);
     w.b.DispatchMessages();assert(w.b.incomingMsgs.empty());
     assert(got.count(body[0])==expected.second);
   };
   auto x=[&](int i){return std::vector<int>{0,b,c,t}.at(i)^dither;};
   int i=std::vector<int>{0,2,1}.at(edge), j=std::vector<int>{1,3,2}.at(edge);
   // Calibration bookings on the bridge face a larger inherited due D.
   // We are not allowed to delay D or change its assigned receiver.
   send("Q","Base",edge==2?"D423":"D4",.25,true);
   std::string receiver=edge==2&&reserved?"Lab":"Base";
   send("P",receiver,std::string{'L',char('0'+x(i))},.5,true);
   send("Q",receiver,std::string{'R',char('0'+x(j))},.75,!cut);
   auto pick=[&](char label){return got.count(label)?got[label]:"-";};
   std::cout<<b<<' '<<c<<' '<<t<<' '<<edge<<' '<<dither<<' '<<cap<<' '
      <<reserved<<' '<<cut<<' '<<pick('L')<<' '<<pick('R')<<' '<<pick('D')<<'\n';
 }
 // Test the later service law independently of the experiment. The stage
 // is selected before the modeled fault and remains fixed through dispatch.
 for(int target:{0,1})for(int stage:{0,1}) {
   World w(6);w.path_available=true;
   assert(w.send("Q","Base",3,.25)); // different old docket still settles
   int committed_stage=stage;
   bool path_works=committed_stage==target;
   w.path_available=path_works;
   bool timely=w.send("P","Base",3,.75);
   w.path_available=true;
   bool later=timely||w.send("P","Base",3,2.);
   assert(timely==path_works&&later);
   std::cout<<"mission "<<target<<' '<<stage<<' '<<timely<<' '<<later<<'\n';
 }
}
