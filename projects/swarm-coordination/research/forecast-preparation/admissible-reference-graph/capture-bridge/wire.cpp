#define main original
#include "staged_replay.inc"
#undef main
int main(){
 for(int z:{0,1})for(int xb:{0,1})for(int ub:{0,1})for(int u0:{0,1})for(int u1:{0,1})
 for(int arm:{0,1,2,3,4}) for(int cap:{2,4,6})for(bool cut:{false,true}){
   // A,B have common blueprint orientation, as do C,T; the relative
   // chart between the two components is still unknown before this assay.
   World w(6);Ref ref{6,{},{}};
   auto spare=std::make_shared<TeamNode>(*w.b.team->at("Base"));
   spare->name="Lab";w.b.team->emplace("Lab",spare);
   auto auxiliary=std::make_shared<TeamNode>(*spare);
   auxiliary->name="Side";w.b.team->emplace("Side",auxiliary);
   w.b.endpoints["Lab:7"].push_back({"Lab"});
   std::map<char,std::string> box;
   for(auto id:{"Base","Lab"})
     w.app.callbacks[std::string(id)+":7"]=[&](auto,auto,auto,auto msg){box[msg[0]]=msg;};
   // The native model uses the originating radio configuration to check
   // both ends. Model the smaller *residual* Lab room by delivering actual
   // pre-existing Lab traffic, not by changing the Lab node configuration.
   auto send=[&](std::string src,std::string dst,std::string body,double t,bool clear){
     now=t;w.path_available=clear;
     auto ts=Ref::valid(ref.tx[src],t),rs=Ref::valid(ref.rx[dst],t);
     bool tx=ts+body.size()<=6;
     if(tx)ref.tx[src].emplace_back(t,body.size());
     bool rx=tx&&clear&&rs+body.size()<=6;
     if(rx)ref.rx[dst].emplace_back(t,body.size());
     w.b.incomingMsgs.push_back({src,dst,body});w.b.DispatchMessages();
     assert(w.b.incomingMsgs.empty()&&box.count(body[0])==rx);
   };
   send("Q","Base","D423",0,true);
   if(cap!=6) {
     send("Side","Lab","G"+std::string(5-cap,'0'),.125,true);
     assert(box.count('G'));
   }
   bool whole=arm==0;
   send("P",whole?"Lab":"Base",std::string{'L',char('0'+(xb^(whole?u1:ub)))},.25,true);
   if(arm==4) {
     // Strong comparison: the second producer is allowed the qualified
     // current reference too. Pack both values plus the active-era tag.
     int content=4+2*(ub^u1)+(xb^z^u1);
     send("Q","Lab",std::string{'M',char('0'+content)},.5,!cut);
   } else send("Q","Lab",std::string{'R',char('0'+(xb^z^u1))},.5,!cut);
   if(arm==2||arm==3){
     bool fresh=arm==2;
     // Two reference observations are made at the producing fixture.
     // The epoch marker and value are encoded into a finite nibble alphabet.
     auto packed=(fresh?2:0)+(ub^(fresh?u1:u0));
     send("P","Lab",std::string{'H',char('0'+packed)},.75,true);
   }
   auto payload=[&](char a){return box.count(a)?box.at(a):"-";};
   std::cout<<z<<' '<<xb<<' '<<ub<<' '<<u0<<' '<<u1<<' '<<arm<<' '<<cap<<' '<<cut
     <<' '<<payload('L')<<' '<<payload(arm==4?'M':'R')<<' '<<payload('H')<<' '<<payload('D')<<'\n';
 }
 // Configuration audit, not a policy available to any of the trials.
 // In the pinned broker the caller supplies the sender configuration
 // to the radio path. Duplicating a relative-cap test with Lab's own
 // field changed would silently leave this physical budget unchanged.
 World u(6);
 u.b.team->at("Base")->radio.capacity=16; // nominal two-byte config
 assert(u.send("P","Base",4,.25));
 World v(6);
 v.b.team->at("P")->radio.capacity=16;
 assert(!v.send("P","Base",4,.25));
 std::cout<<"configuration check: both limits use the sending configuration\n";
}
