// Fixture wrapper around the selected pinned SubT broker model.
#define main pinned_main
#include "upstream_replay.cpp"
#undef main

int main(){
 unsigned cap,k,count;
 while(std::cin>>cap>>k>>count){
   World w(cap);
   auto& b=w.b;
   std::string got;
   b.endpoints["Q:7"]={{"Q"}};
   auto callback=[&](auto src,auto,auto,auto v){got=src+":"+v;};
   w.app.callbacks["Base:7"]=callback;
   w.app.callbacks["Q:7"]=callback;
   for(unsigned j=0;j<k;++j){
     const auto name="Bank"+std::to_string(j);
     auto t=std::make_shared<TeamNode>();
     t->name=name;
     t->radio=(*b.team)["Base"]->radio;
     (*b.team)[name]=t;
     b.endpoints[name+":7"]={{name}};
     w.app.callbacks[name+":7"]=callback;
   }
   for(unsigned i=0;i<count;++i){
     unsigned at,good;std::string from,to,value;
     assert(bool(std::cin>>at>>good>>from>>to>>value));
     now=at/8.;w.path_available=good;got.clear();
     b.incomingMsgs.push_back({from,to,value});
     b.DispatchMessages();
     assert(b.incomingMsgs.empty());
     // The audit reports actual native counters, distinct from
     // whether a recipient acknowledged an operation.
     std::cout<<(got.empty()?"-":got)<<","<<w.state(from).bytes_sent_this_epoch
              <<std::endl;
   }
 }
}
