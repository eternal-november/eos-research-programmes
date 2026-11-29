#include "scope.cpp"
#include "enqueue.inc"
int main(int argc,char**argv) {
 assert(argc==3);
 const double at=std::stoll(argv[2])/1.e6;
 std::string branch=argv[1];
 assert(branch=="none"||branch=="early"||branch=="late"||branch=="lost");
 Fixture f(8);
 std::string notice;
 f.w.app.callbacks["Base:7"]=[&](auto src,auto,auto,const auto& body) {
   assert(src=="P" && body=="R1" && notice.empty());
   notice=body;
 };
 auto arm=[&](double t,bool sending,bool reachable){
   f.frame(t,pins(reachable?900:2000,40));
   if(sending)f.w.b.OnMessage({"P","Base","R1"});
   if(t<at)f.w.b.OnMessage({"Q","Far","side"});
   f.w.b.DispatchMessages();
   assert(f.w.b.incomingMsgs.empty());
   std::cout<<(notice.empty()?"-":notice)<<' '<<f.w.state("P").bytes_sent_this_epoch<<' '
     <<f.w.state("Base").bytes_received_this_epoch<<' '<<f.side.size()<<std::endl;
 };
 arm(at-.1,branch=="early"||branch=="lost",branch!="lost");
 char ack;
 assert(std::cin>>ack && ack=='c'); // writer cut lies between these calls
 arm(at+.01,branch=="late",true);
}
