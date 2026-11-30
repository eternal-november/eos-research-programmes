#include "scope.cpp"
#include "enqueue.inc"
int main(int argc,char**argv){
 assert(argc==4);
 auto cap=std::stoi(argv[1]);
 bool prior=std::stoi(argv[2]);
 const std::string exact=argv[3];
 Fixture f(cap);
 int side=0;std::string obs;
 f.w.app.callbacks["Base:7"]=[&](auto src,auto,auto,const auto& body){
   if(src=="Q"){assert(body=="side");++side;}
   else {assert(src=="P"&&body==exact);obs+="B";}
 };
 f.w.app.callbacks["Far:7"]=[&](auto src,auto,auto,const auto& body){
   if(src=="J"){assert(body=="side");++side;}
   else {assert(src=="P"&&body==exact);obs+="F";}
 };
 auto report=[&](){std::cout<<side<<" "<<(obs.empty()?"-":obs)<<" "
           <<f.w.state("Base").bytes_received_this_epoch<<" "
           <<f.w.state("Far").bytes_received_this_epoch<<std::endl;};
 f.frame(1.0,pins(900,40));
 f.w.b.OnMessage({"Q","Base","side"});
 f.w.b.OnMessage({"J","Far","side"});
 if(prior)f.w.b.OnMessage({"P","Base",exact});
 f.w.b.DispatchMessages(); report();
 std::string dest;assert(std::cin>>dest);
 f.frame(1.1,pins(900,40));obs.clear();
 if(dest=="B"||dest=="F")f.w.b.OnMessage({"P",dest=="B"?"Base":"Far",exact});
 f.w.b.DispatchMessages(); report();
}
