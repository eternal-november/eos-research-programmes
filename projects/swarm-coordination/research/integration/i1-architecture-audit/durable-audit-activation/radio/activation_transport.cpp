#include "scope.cpp"
#include "enqueue.inc"
int main(int argc,char**argv) {
 assert(argc==9);
 const int cap=std::stoi(argv[1]);
 const bool contact=std::stoi(argv[2]), stale_first=std::stoi(argv[3]),qualify=std::stoi(argv[4]);
 const std::string proposal=argv[5], result=argv[6], second=argv[7];
 const bool split=std::stoi(argv[8]);
 Fixture f(cap);
 std::string got;
 bool side=false;
 f.w.app.callbacks["Base:7"]=[&](auto src,auto,auto,const auto& body){
     if(src=="Q"){assert(body=="side");side=true;}
     if((src=="P"||src=="J")&&qualify) got+=body;
 };
 f.frame(2.001,pins(contact?900:2000,contact?40:2000));
 if(stale_first)f.w.b.OnMessage({"Far","Base","s"});
 f.w.b.OnMessage({"Q","Base","side"});
 for(auto packet:{proposal,result,second})
    if(packet!="-")f.w.b.OnMessage({split && packet.size()==1 && packet[0]>='0' && packet[0]<='2' ? "J" : "P","Base",packet});
 f.w.b.DispatchMessages();
 if(got.empty())got="-";
 std::cout<<side<<" "<<got<<" "<<f.w.state("Base").bytes_received_this_epoch<<" "
             <<(f.w.state("P").bytes_sent_this_epoch+f.w.state("J").bytes_sent_this_epoch)<<std::endl;
}
