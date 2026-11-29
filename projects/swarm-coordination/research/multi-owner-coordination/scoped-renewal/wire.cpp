#define main inherited
#include "staged_replay.inc"
#undef main
int main() {
 for(int actual:{0,1,2})for(int loss:{0,1,2})for(int cap:{4,5,6}){
   World w(cap); Ref ref{unsigned(cap),{},{}};
   auto lab=std::make_shared<TeamNode>(*w.b.team->at("Base"));
   lab->name="Lab";w.b.team->emplace("Lab",lab);
   auto src=std::make_shared<TeamNode>(*w.b.team->at("Q"));
   src->name="RS";w.b.team->emplace("RS",src);
   w.b.endpoints["Lab:7"].push_back({"Lab"});
   std::map<char,std::string> box;
   for(auto n:{"Base","Lab"})w.app.callbacks[std::string(n)+":7"]=[&](auto src,auto dst,auto,auto v){
     if(v[0]=='D')assert(src=="Q");
     else assert(src==(v[0]=='L'?"P":"RS"));
     box[v[0]]=v;
   };
   auto put=[&](std::string s,std::string d,std::string v,double t,bool good){
     now=t;w.path_available=good;
     auto e=ref.send(s,d,v.size(),t,good);
     w.b.incomingMsgs.push_back({s,d,v});w.b.DispatchMessages();
     assert(w.b.incomingMsgs.empty()&&box.count(v[0])==e.second);
   };
   put("Q","Base","D42",0,true);
   put("P","Base",std::string{'L',char('0'+(actual==0||actual==2))},.25,loss!=1);
   put("RS","Lab",std::string{'R',char('0'+(actual==1||actual==2))},.5,loss!=2);
   assert(box['D']=="D42");
   auto read=[&](char k){return box.count(k)?box[k]:"-";};
   std::cout<<actual<<' '<<loss<<' '<<cap<<' '<<read('L')<<' '<<read('R')<<' '<<read('D')<<'\n';
 }
}
