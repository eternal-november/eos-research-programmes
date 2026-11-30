#include <array>
#include "scope.cpp"
#include "enqueue.inc"
int main(int argc,char **argv){
 assert(argc==6);
 unsigned cap=std::stoi(argv[1]), copies=std::stoi(argv[2]), reachable=std::stoi(argv[3]);
 bool reserve_send=std::stoi(argv[4]);
 std::string value=argv[5],sender="-",data="-";
 assert(value=="0"||value=="1");
 std::array<std::string,3> id{"P","J","Far"};
 std::array<std::string,3> stored{"-","-","-"};
 Fixture f(cap);
 bool side=false;
 for(unsigned i=0;i<3;i++){
  f.w.b.endpoints[id[i]+":7"]={{id[i]}};
  f.w.app.callbacks[id[i]+":7"]=[&,i](auto from,auto,auto,const auto &x){
   assert(from=="Base"&&x==value);stored[i]=x;
  };
 }
 f.w.app.callbacks["Base:7"]=[&](auto from,auto,auto,const auto &x){
  if(from=="Q"){assert(x=="side");side=true;}
  else if(sender=="-"){assert(x==value);sender=from;data=x;}
 };
 f.frame(.25,pins(900,40));
 for(unsigned i=0;i<3;i++)if(copies&(1u<<i))f.w.b.OnMessage({"Base",id[i],value});
 f.w.b.DispatchMessages();
 auto early=f.w.state("Base").bytes_sent_this_epoch;
 for(unsigned i=0;i<3;i++)assert((stored[i]!="-")==bool(copies&(1u<<i)));
 auto p=pins(reachable&1?900:2000,reachable&2?40:2000);
 for(auto &x:p)if(x.id=="Far")x.p.p.x=reachable&4?20:2000;
 f.frame(2.001,p);
 f.w.b.OnMessage({"Q","Base","side"});
 for(unsigned i:{2u,0u,1u})if(stored[i]!="-"&&(i!=2||reserve_send))
   f.w.b.OnMessage({id[i],"Base",stored[i]});
 f.w.b.DispatchMessages();
 auto tx=f.w.state("P").bytes_sent_this_epoch+f.w.state("J").bytes_sent_this_epoch+
   f.w.state("Far").bytes_sent_this_epoch+f.w.state("Q").bytes_sent_this_epoch;
 std::cout<<side<<" "<<sender<<" "<<data<<" "<<early<<" "<<tx<<" "
          <<f.w.state("Base").bytes_received_this_epoch<<"\n";
}
