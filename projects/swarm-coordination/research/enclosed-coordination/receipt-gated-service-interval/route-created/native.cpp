#include "scope.cpp"
#include "enqueue.inc"

int main(int argc,char**argv){
 assert(argc==3);
 int world=std::stoi(argv[1]), loss=std::stoi(argv[2]);
 Fixture f(4);
 int side=0,old=0;
 std::string received="-";
 f.w.app.callbacks["Base:7"]=[&](auto src,auto,auto,const auto& v){
   assert(src=="P"&&received=="-");received=v;
 };
 f.w.app.callbacks["Q:7"]=[&](auto src,auto,auto,const auto& v){
   if(src=="J"&&v=="owed")++old;
 };
 f.w.app.callbacks["Far:7"]=[&](auto src,auto,auto,const auto& v){
   if(src=="Q"&&v=="side")++side;
 };
 auto send=[&](double t,std::string s,std::string d,std::string v,bool blocked){
    f.frame(t,pins(blocked?2000:0,0));f.w.b.OnMessage({s,d,v});
    f.w.b.DispatchMessages();assert(f.w.b.incomingMsgs.empty());
 };
 send(.0625,"Q","Far","side",false);
 send(.125,"J","Q","owed",false);
 std::string action;
 int tick=-1;
 while(std::cin>>action){
   if(action=="end")break;
   ++tick;
   received="-";
   if(action=="sense")send(tick+.25,"P","Base",std::to_string(world),loss==1);
   if(action=="A"||action=="B")send(tick+.25,"P","Base",action,loss==2&&action=="A");
   std::cout<<tick<<" "<<received<<" "<<old<<" "<<side<<" "
            <<f.w.state("P").bytes_sent_this_epoch<<std::endl;
 }
}
