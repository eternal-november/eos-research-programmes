#include "scope.cpp"
#include "enqueue.inc"

int main(int n,char**a){
 assert(n==7);
 int world=std::stoi(a[1]),epoch=std::stoi(a[2]),shared=std::stoi(a[3]);
 int cap=std::stoi(a[4]),drop=std::stoi(a[5]),early=std::stoi(a[6]);
 Fixture f(cap);
 f.w.b.endpoints["J:7"]={{"J"}};
 int old=0,side=0;std::string route="-",scope="-",received="-";
 f.w.app.callbacks["Base:7"]=[&](auto src,auto,auto,const auto& v){
    if(src=="P"&&v.size()==1){if(v=="A"||v=="B")received=v;else route=v;}
    if(src=="J")scope=v;
 };
 f.w.app.callbacks["Q:7"]=[&](auto src,auto,auto,const auto& v){
    if(src=="J"&&v=="owed")++old;
 };
 f.w.app.callbacks["Far:7"]=[&](auto src,auto,auto,const auto& v){
    if(src=="Q"&&v=="side")++side;
    if(src=="J")scope=v;
 };
 auto send=[&](double t,std::string s,std::string d,std::string v,bool blocked){
    f.frame(t,pins(blocked&&s=="P"?2000:0,blocked&&s=="J"?2000:0));f.w.b.OnMessage({s,d,v});
    f.w.b.DispatchMessages();assert(f.w.b.incomingMsgs.empty());
 };
 send(.0625,"J","Q","owed",false);
 send(1.0625,"Q","Far","side",false);
 // Report and scope publication stay strictly ordered. The old sender's
 // earlier window has aged before the new scope message.
 if(early)send(1.125,"P","Base",std::to_string(world),drop==2);
 send(1.1875,"J",shared?"Far":"Base",std::to_string(epoch),drop==1);
 std::cout<<route<<" "<<scope<<" "<<old<<" "<<side<<" "
          <<f.w.state("P").bytes_sent_this_epoch<<" "<<f.w.state("J").bytes_sent_this_epoch<<std::endl;
 std::string action;
 int tick=-1;
 while(std::cin>>action){
   if(action=="end")break;
   ++tick;received="-";route="-";
   if(action=="sense")send(tick+1.25,"P","Base",std::to_string(world),false);
   if(action=="A"||action=="B")send(tick+1.25,"P","Base",action,false);
   std::cout<<tick<<" "<<received<<" "<<route<<" "<<old<<" "<<side<<std::endl;
 }
}
