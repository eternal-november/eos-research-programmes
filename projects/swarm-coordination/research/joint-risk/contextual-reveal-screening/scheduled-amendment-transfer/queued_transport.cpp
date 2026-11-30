#include "scope.cpp"
#include "enqueue.inc"
int main(int argc,char**argv) {
 assert(argc==4);
 const double at=std::stoll(argv[3])/1.e6;
 std::string proof=argv[1], notice=argv[2];
 assert(proof=="older"||proof=="fresh"||proof=="withheld");
 assert(notice=="none"||notice=="early"||notice=="late"||notice=="lost");
 Fixture f(8);
 int g=0; bool r=false;
 f.w.app.callbacks["Base:7"]=[&](auto src,auto,auto,const auto& body) {
   assert(src=="P");
   if(body=="G0"||body=="G1"){assert(!g);g=1+(body=="G1");}
   else {assert(body=="R1" && !r);r=true;}
 };
 auto arm=[&](double t,const std::string& data,bool reachable,bool side){
   f.frame(t,pins(reachable?900:2000,40));
   if(!data.empty())f.w.b.OnMessage({"P","Base",data});
   if(side)f.w.b.OnMessage({"Q","Far","side"});
   f.w.b.DispatchMessages();
   assert(f.w.b.incomingMsgs.empty());
 };
 auto print=[&](){
   std::cout<<g<<' '<<r<<' '<<f.w.state("P").bytes_sent_this_epoch<<' '
     <<f.w.state("Base").bytes_received_this_epoch<<' '<<f.side.size()<<std::endl;
 };
 arm(at-.30,proof=="withheld"?"":proof=="older"?"G0":"G1",true,false);
 arm(at-.10,(notice=="early"||notice=="lost")?"R1":"",notice!="lost",true);
 print();
 char ack;
 assert(std::cin>>ack && ack=='c');
 arm(at+.01,notice=="late"?"R1":"",true,false);
 print();
}
