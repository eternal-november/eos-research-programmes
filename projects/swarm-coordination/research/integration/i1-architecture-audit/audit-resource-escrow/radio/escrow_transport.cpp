#include "scope.cpp"
#include "enqueue.inc"
int main(int argc,char**argv){
 assert(argc==6);
 Fixture f(std::stoi(argv[1]));
 bool contact=std::stoi(argv[2]), prior=std::stoi(argv[3]);
 f.frame(2.001,pins(contact?900:2000,contact?40:2000));
 std::string accepted; bool side=false;
 f.w.app.callbacks["Base:7"]=[&](auto src,auto,auto,const auto& body){
   if(src=="Q"){assert(body=="side");side=true;}
   if(src=="P" || src=="J")accepted+=body;
 };
 if(prior)f.w.b.OnMessage({"Far","Base","s"});
 f.w.b.OnMessage({"Q","Base","side"});
 for(int k=4;k<=5;++k){
   std::string v=argv[k];
   if(v!="-") f.w.b.OnMessage({v[0]<'x'?"P":"J","Base",v});
 }
 f.w.b.DispatchMessages();
 std::cout<<side<<" "<<(accepted.empty()?"-":accepted)<<" "
          <<f.w.state("Base").bytes_received_this_epoch<<std::endl;
}
