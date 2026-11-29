#define main upstream_main
#include "upstream_replay.cpp"
#undef main

int main(){
 unsigned count;
 while(std::cin>>count){
   World w(2);
   auto& b=w.b;
   std::string got;
   auto callback=[&](auto src,auto,auto,auto v){got=src+":"+v;};
   w.app.callbacks["Q:7"]=callback;
   auto add=[&](auto name){
     auto t=std::make_shared<TeamNode>();
     t->name=name;t->radio=(*b.team)["Base"]->radio;
     (*b.team)[name]=t;
     b.endpoints[name+":7"]={{name}};
     w.app.callbacks[name+":7"]=callback;
   };
   for(int j=0;j<3;++j){
     auto a=std::to_string(j);add("S"+a);add("D"+a);
   }
   for(int j=0;j<4;++j)add("B"+std::to_string(j));
   for(unsigned j=0;j<count;++j){
     unsigned at,ok;std::string from,to,value;
     assert(bool(std::cin>>at>>ok>>from>>to>>value));
     now=at/8.;w.path_available=ok;got.clear();
     b.incomingMsgs.push_back({from,to,value});
     b.DispatchMessages();
     assert(b.incomingMsgs.empty());
     std::cout<<(got.empty()?"-":got)<<","<<w.state(from).bytes_sent_this_epoch<<std::endl;
   }
 }
}
