#include "scope.cpp"
#include "enqueue.inc"
int main(int argc,char**argv){
 assert(argc==11);
 auto cap=std::stoi(argv[1]);
 const bool reserve=std::stoi(argv[2]), audit=std::stoi(argv[3]);
 const bool early=std::stoi(argv[4]),late=std::stoi(argv[5]),exists=std::stoi(argv[6]);
 const bool qualified=std::stoi(argv[7]),reset=std::stoi(argv[8]),once=std::stoi(argv[9]);
 const std::string code=argv[10];
 assert(code.size()==1 && code[0]>='0'&&code[0]<='2');
 Fixture f(cap);
 std::string archive;
 bool first_paid=false,second_paid=false;
 int used_early=0,used_late=0;
 f.w.app.callbacks["Base:7"]=[&](auto src,auto,auto,const auto& body){
   if(src=="Q") {
     if(body=="pre") {assert(!first_paid);first_paid=true;}
     else if(body=="side") {assert(!second_paid);second_paid=true;}
     else assert(false);
   }
   if(src=="P"&&qualified) {
     assert(body==code);
     archive=body;
   }
 };
 f.frame(1.,pins(early?900:2000,40));
 f.w.b.OnMessage({"Q","Base","pre"});
 if(reserve) f.w.b.OnMessage({"P","Base",code});
 f.w.b.DispatchMessages();
 used_early=f.w.state("Base").bytes_received_this_epoch;
 const int early_fresh=archive.empty()?0:1;
 f.frame(reset?2.001:2.0,pins(late?900:2000,40));
 f.w.b.OnMessage({"Q","Base","side"});
 bool request=audit && exists && (!once || archive.empty());
 if(request) f.w.b.OnMessage({"P","Base",code});
 f.w.b.DispatchMessages();
 used_late=f.w.state("Base").bytes_received_this_epoch;
 std::cout<<first_paid<<" "<<second_paid<<" "<<early_fresh<<" "
          <<(archive.empty()?"-":archive)<<" "<<used_early<<" "<<used_late
          <<" "<<request<<std::endl;
}
