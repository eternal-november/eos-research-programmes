#define main predecessor_main
#include "upstream_replay.cpp"
#undef main
#include <cstdlib>

int main(int argc,char** argv) {
 assert(argc==8);
 unsigned d=std::stoul(argv[1]), e=std::stoul(argv[2]), T=std::stoul(argv[3]);
 const std::string primary=argv[4], mode=argv[5], feedback=argv[6], sink=argv[7];
 assert(d>0 && e>0 && T>=d+e);
 assert(primary=="clear" || primary=="full" || primary=="nominal");
 assert(mode=="spill" || mode=="first" || mode=="preflight" || mode=="stop");
 assert(feedback=="visible" || feedback=="muted");
 assert(sink=="separate" || sink=="shared");
 World w(std::max({T,d,e}));
 auto node=[&](std::string name,unsigned cap){
  auto n=std::make_shared<TeamNode>();
  n->name=name;n->radio=w.b.team->at("P")->radio;n->radio.capacity=8*cap;
  w.b.team->emplace(name,n);
  w.b.endpoints[name+":7"]={{name}};
 };
 w.b.team->at("Base")->radio.capacity=8*d;
 node("S",T);node("Hot",T);node("Hold",T);node("Spill",d);node("Optional",T);node("Late",e);
 int qc=0; bool E=false,U=false;
 for(std::string rx:{"Base","Spill"}) {
   w.app.callbacks[rx+":7"]=[&,rx](auto from,auto,auto,auto body){
     if(from=="S"){
       assert(body==std::string(d,'q'));
       ++qc;
       const std::string s="python3 -B sink.py "+rx+" "+sink;
       if(std::system(s.c_str())!=0)std::abort();
     }
     if(from=="Optional"){
       assert(rx=="Spill" && body==std::string(d,'u')); U=true;
     }
   };
 }
 w.app.callbacks["Late:7"]=[&](auto from,auto,auto,auto body){
   assert(from=="S" && body==std::string(e,'e')); E=true;
 };
 auto emit=[&](std::string from,std::string to,std::string body,int t){
   now=t/16.0;
   w.b.incomingMsgs.push_back({from,to,body});
   w.b.DispatchMessages();
   assert(w.b.incomingMsgs.empty());
 };
 // Pinned attempt_send uses the current S transmitter's configuration
 // for both TX and RX checks, not the destination's configured capacity.
 const unsigned warm=primary=="full"?T:primary=="clear"?T-d:d;
 emit("Hot","Base",std::string(warm,'p'),8);
 emit("Hold","Spill",std::string(T-d,'h'),12);
 bool first=mode=="first" || mode=="stop";
 if(mode=="preflight"){
   // Source-local read in the harness; not a stock remote API.
   first=w.state("Base").bytes_received_this_epoch + d <= T;
 }
 if(first)emit("S","Base",std::string(d,'q'),24);
 const bool reported=first && qc>0 && feedback=="visible";
 // At this authored in-process drain, an observed callback consumes
 // the semantic key. Treating a muted outcome as negative is an ablation.
 bool spill=!first || (!reported && mode=="first");
 if(spill)emit("S","Spill",std::string(d,'q'),25);
 emit("S","Late",std::string(e,'e'),26);
 emit("Optional","Spill",std::string(d,'u'),27);
 std::cout<<qc<<" "<<int(E)<<" "<<int(U)<<" "<<int(reported)<<" "
          <<w.state("S").bytes_sent_this_epoch<<" "<<w.state("Base").bytes_received_this_epoch<<"\n";
}
