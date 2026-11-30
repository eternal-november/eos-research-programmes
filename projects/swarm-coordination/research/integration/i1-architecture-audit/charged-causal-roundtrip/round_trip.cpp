#include <array>
#include "scope.cpp"
#include "enqueue.inc"
int main(int argc,char **argv){
 assert(argc==10);
 const unsigned cap=std::stoi(argv[1]), reach=std::stoi(argv[2]);
 const bool fallback=std::stoi(argv[3]), separate=std::stoi(argv[4]);
 const bool late=std::stoi(argv[5]), long_hold=std::stoi(argv[6]), request_link=std::stoi(argv[7]);
 const long offset=std::stol(argv[8]);
 const std::string result=argv[9], issuer=separate?"Auth":"Base";
 assert(result=="0"||result=="1");
 const std::array<std::string,3> ids{"P","J","Far"};
 std::array<std::string,3> copies{"-","-","-"};
 Fixture f(cap);
 auto owner=std::make_shared<TeamNode>();
 owner->name="Auth";owner->radio=f.w.b.team->at("P")->radio;
 f.w.b.team->emplace("Auth",owner);
 f.w.b.endpoints["Auth:7"]={{"Auth"}};
 bool request=false,diagnostic=false;
 int allowance=0;
 std::string got="-",who="-";
 for(unsigned i=0;i<3;i++){
   f.w.b.endpoints[ids[i]+":7"]={{ids[i]}};
   f.w.app.callbacks[ids[i]+":7"]=[&,i](auto src,auto,auto,const auto &x){
      if(i==2&&(x=="a"||x=="b")){assert(src==issuer&&allowance==0);allowance=x=="a"?1200:700;}
      else{assert(src=="Base"&&x==result);copies[i]=x;}
   };
 }
 f.w.app.callbacks["Auth:7"]=[&](auto src,auto,auto,const auto &x){
  assert(src=="Far"&&x=="r"&&separate);request=true;
 };
 f.w.app.callbacks["Base:7"]=[&](auto src,auto,auto,const auto &x){
  if(x=="r"){assert(src=="Far"&&!separate);request=true;}
  else if(src=="Q"){assert(x=="side");diagnostic=true;}
  else if(got=="-"){assert(x==result);got=x;who=src;}
 };
 auto frame=[&](int ms,int px,int jx,int fx){
   auto p=pins(px,jx);
   for(auto &x:p)if(x.id=="Far")x.p.p.x=fx;
   p.push_back({"Auth",{{80}}});
   f.frame(ms*.001,p);
 };
 auto charge=[](const auto& log){
   unsigned n=0;for(auto [t,b]:log)if(t>2.0)n+=b;return n;
 };
 frame(250,900,40,20);
 for(auto s:ids)f.w.b.OnMessage({"Base",s,result});
 f.w.b.DispatchMessages();
 for(auto s:copies)assert(s==result);
 auto replication=f.w.state("Base").bytes_sent_this_epoch;
 assert(replication==3);

 const int start=2001, issue=2201, stop=late?3051:2501, tail=50;
 const long r0=offset+start;  // one monotonic same-incarnation clock
 frame(start,900,40,request_link?20:2000);
 if(fallback)f.w.b.OnMessage({"Far",issuer,"r"});
 f.w.b.DispatchMessages();
 auto req_tx=charge(f.w.state("Far").bytes_sent);
 auto req_rx=charge(f.w.state(issuer).bytes_received);
 assert(req_tx==fallback&&req_rx==request);
 frame(issue,900,40,20);
 // This trusted one-request fixture grants a single scope only in
 // response to the actual request. The grant warrants a fixed residual.
 if(request)f.w.b.OnMessage({issuer,"Far",long_hold?"a":"b"});
 f.w.b.DispatchMessages();
 auto grant_tx=charge(f.w.state(issuer).bytes_sent);
 auto grant_rx=charge(f.w.state("Far").bytes_received);
 assert(grant_tx==request&&grant_rx==(allowance>0));
 const long now=offset+stop;
 // Rate error +/-2%. The committed old return has a declared
 // application tail bound; it is not inferred from a lexical timestamp.
 const bool permitted=allowance>0&&102*(now-r0+tail)<=98*allowance;
 if(permitted)assert(stop+tail<=issue+allowance);
 frame(stop,reach&1?900:2000,reach&2?40:2000,reach&4?20:2000);
 f.w.b.OnMessage({"Q","Base","side"});
 if(permitted)f.w.b.OnMessage({"Far","Base",copies[2]});
 for(int i:{0,1})f.w.b.OnMessage({ids[i],"Base",copies[i]});
 f.w.b.DispatchMessages();
 const auto rx=f.w.state("Base").bytes_received_this_epoch;
 // The time series loses evicted bytes from the window on new TX.
 // For all cases the output counts data-stage attempts separately
 // by checking the native debit timestamps at the actual send cut.
 unsigned tail_tx=0;
 for(auto s:std::vector<std::string>{"Far","P","J","Q"})
   for(auto [t,b]:f.w.state(s).bytes_sent)if(t==stop*.001)tail_tx+=b;
 std::cout<<diagnostic<<" "<<who<<" "<<got<<" "<<replication<<" "<<req_tx<<" "<<req_rx<<" "
   <<grant_tx<<" "<<grant_rx<<" "<<permitted<<" "<<tail_tx<<" "<<rx<<"\n";
}
