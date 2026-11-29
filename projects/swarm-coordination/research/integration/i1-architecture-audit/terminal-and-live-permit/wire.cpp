#define main inherited
#include "staged_replay.inc"
#undef main
int main(int argc,char** argv){
 if(argc!=6)return 2;
 const int limit=std::stoi(argv[1]);std::string old=argv[2],bridge=argv[3],previous=argv[4],mode=argv[5];
 World w(limit);Ref direct{unsigned(limit),{},{}};
 auto z=std::make_shared<TeamNode>(*w.b.team->at("Base"));z->name="D";w.b.team->emplace("D",z);
 auto y=std::make_shared<TeamNode>(*z);y->name="R";w.b.team->emplace("R",y);
 std::map<char,std::string> in;
 w.app.callbacks["Base:7"]=[&](auto source,auto,auto,auto bytes){
    assert(source==(bytes[0]=='D'?"D":(bytes[0]=='K'?"Q":((bytes[0]=='N'||bytes[0]=='P')?"P":"R"))));
    in[bytes[0]]=bytes;
 };
 auto put=[&](std::string from,std::string payload,double at,bool ok){
    now=at;w.path_available=ok;
    auto e=direct.send(from,"Base",payload.size(),at,ok);
    w.b.incomingMsgs.push_back({from,"Base",payload});w.b.DispatchMessages();
    assert(w.b.incomingMsgs.empty()&&in.count(payload[0])==e.second);
 };
 put("D","D42",0,true);
 // Old result left the source before the replacement's bridge existed.
 put("P",old,.25,mode!="old-lost");
 put("R",previous,.5,mode!="prior-lost");
 if(bridge!="-")put("Q",bridge,.75,mode!="bridge-lost");
 auto payload=[&](char c){return in.count(c)?in.at(c):"-";};
 assert(payload('D')=="D42");
 std::cout<<(payload('P')!="-"?payload('P'):payload('N'))<<' '<<payload('K')<<' '<<(payload('F')!="-"?payload('F'):(payload('S')!="-"?payload('S'):payload('O')))<<' '<<payload('D')<<'\n';
}
