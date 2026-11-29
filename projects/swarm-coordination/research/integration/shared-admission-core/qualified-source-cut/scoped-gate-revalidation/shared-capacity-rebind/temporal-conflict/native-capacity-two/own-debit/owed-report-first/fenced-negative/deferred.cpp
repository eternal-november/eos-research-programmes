#define main predecessor_main
#include "upstream_replay.cpp"
#undef main
#include <cstdlib>
#include <sys/wait.h>

int main(int argc,char** argv){
 assert(argc==5);
 const std::string prior=argv[1],queue=argv[2],mode=argv[3],tail=argv[4];
 assert(tail=="local"||tail=="none");
 assert(prior=="pending"||prior=="old");
 assert(queue=="queued"||queue=="inflight"||queue=="none");
 assert(mode=="read"||mode=="filter"||mode=="sink"||mode=="joint");
 const bool sinkFence=mode=="sink"||mode=="joint";
 const bool chargeFence=mode=="filter"||mode=="joint";
 auto actor=[](const std::string& receiver,const std::string& op){
    const std::string call="python3 -B sink.py "+receiver+" "+op;
    const int s=std::system(call.c_str());
    assert(s>=0 && WIFEXITED(s));
    const int out=WEXITSTATUS(s);
    assert(out==0||out==10||out==20);
    return out;
 };
 World w(2);
 for(auto name:{"Spill","Courier","Maint","Old"}) {
   auto n=std::make_shared<TeamNode>();
   n->name=name;n->radio=w.b.team->at("P")->radio;
   w.b.team->emplace(name,n);w.b.endpoints[std::string(name)+":7"]={{name}};
 }
 int onAir=0, denied=0;
 bool independent=false;
 for(const std::string r:{"Base","Spill"})
   w.app.callbacks[r+":7"]=[&,r](auto from,auto,auto,auto value){
     if(value=="q"){
       assert((r=="Base"&&from=="Old")||(r=="Spill"&&from=="Courier"));
       ++onAir;
       if(actor(r,"commit")==20)++denied;
     }else{
       assert(r=="Base" && from=="Maint" && value=="uu");
       independent=true;
     }
   };
 auto send=[&](const char* s,const char* r,const char* m,int t){
   assert(now<=t/16.0);
   now=t/16.0;
   w.b.incomingMsgs.push_back({s,r,m});
   w.b.DispatchMessages();
   assert(w.b.incomingMsgs.empty());
 };
 if(prior=="old")send("Old","Base","q",4);
 // This marked handoff is local, durable and on the sink's own cut.
 int witness=actor("Base",sinkFence?"retire":"read");
 assert(witness==(prior=="old"?10:0));
 if(witness==0)send("Courier","Spill","q",20);
 // The harness-visible queue is controlled by a per-key ingress
 // filter. A submitted copy modeled as already past it cannot be
 // recalled; it becomes native chargeable before the new duty.
 // A separate already released local worker can reach the old
 // effect owner without ever crossing the broker ingress.
 if(tail=="local" && actor("Base","commit")==20)++denied;
 if(queue=="inflight"||(queue=="queued"&&!chargeFence))send("Old","Base","q",24);
 send("Maint","Base","uu",25);
 std::cout<<onAir<<" "<<denied<<" "<<independent<<" "
          <<w.state("Base").bytes_received_this_epoch<<"\n";
}
