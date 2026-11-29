#define main inherited
#include "staged_replay.inc"
#undef main
int main(int argc,char** argv){
 if(argc!=2)return 2;
 unsigned cap=std::stoi(argv[1]);
 World w(cap);Ref d{cap,{},{}};
 for(auto x:{"R","D"}){
   auto y=std::make_shared<TeamNode>(*w.b.team->at("Base"));y->name=x;
   w.b.team->emplace(x,y);
 }
 w.b.endpoints["R:7"].push_back({"R"});
 std::map<char,std::string> got;
 std::string held;
 w.app.callbacks["Base:7"]=[&](auto s,auto,auto,auto v){
   assert(s==(v[0]=='D'?"D":v[0]=='K'?"Q":v[0]=='N'||v[0]=='P'?"P":"R"));
   got[v[0]]=v;
 };
 w.app.callbacks["R:7"]=[&](auto s,auto,auto,auto v){assert(s=="P");held=v;};
 auto put=[&](std::string s,std::string dst,std::string body,double t,bool good){
   if(body=="-")return;
   now=t;w.path_available=good;
   auto e=d.send(s,dst,body.size(),t,good);
   w.b.incomingMsgs.push_back({s,dst,body});w.b.DispatchMessages();
   assert(w.b.incomingMsgs.empty());
   if(dst=="R")assert((held==body)==e.second);
   else assert(got.count(body[0])==e.second);
 };
 std::string first,edge;
 if(!(std::cin>>first>>edge))return 3;
 put("P","R",first,0.,edge=="clear");
 std::cout<<(held.empty()?"-":held)<<std::endl;
 std::string base,bundle,clock;
 if(!(std::cin>>base>>bundle>>clock))return 4;
 put("D","Base","D42",2.,true); // earlier send is outside this rolling window
 put("P","Base",base,2.25,true);
 put("R","Base",bundle,2.5,true);
 put("Q","Base",clock,2.75,true);
 assert(got.at('D')=="D42");
 auto p=[&](char c){return got.count(c)?got.at(c):"-";};
 auto left=p('N')!="-"?p('N'):p('P');
 auto right=p('H')!="-"?p('H'):p('F')!="-"?p('F'):p('S');
 std::cout<<left<<' '<<right<<' '<<p('K')<<' '<<p('D')<<std::endl;
}
