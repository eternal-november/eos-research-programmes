#define main upstream_main
#include "upstream_replay.cpp"
#undef main
int main(int argc,char**argv){
 assert(argc==2);World w(std::stoi(argv[1]));
 auto r=std::make_shared<TeamNode>(*w.b.team->at("P"));
 r->name="R";(*w.b.team)["R"]=r;
 std::string result;
 w.app.callbacks["Base:7"]=[&](auto src,auto dst,auto port,auto word){
   assert(dst=="Base"&&port==7&&result.empty());
   result=src+":"+word;
 };
 unsigned t,good;std::string src,key;
 while(std::cin>>t>>src>>good>>key){
   now=t/16.;w.path_available=bool(good);result.clear();
   w.b.incomingMsgs.push_back({src,"Base",key});
   w.b.DispatchMessages();
   assert(w.b.incomingMsgs.empty());
   std::cout<<(result.empty()?"-":result)<<" "<<w.state(src).bytes_sent_this_epoch
     <<" "<<w.state("Base").bytes_received_this_epoch<<std::endl;
 }
}
