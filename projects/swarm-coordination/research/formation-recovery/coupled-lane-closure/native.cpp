#include "scope.cpp"
#include "enqueue.inc"
#include <iomanip>
int main(int n,char** a){
 assert(n==5);
 int lane=std::stoi(a[1]),mode=std::stoi(a[2]),cap=std::stoi(a[3]);
 double tau=std::stod(a[4]);
 assert(lane==0||lane==1);
 Fixture f(cap);
 int side=0,prior=0,got=-1;
 double arrival=-1;
 f.w.app.callbacks["Base:7"]=[&](auto s,auto,auto,const auto& p){
    if(s=="P"&&(p=="0"||p=="1")){got=p[0]-'0';arrival=now;}
 };
 f.w.app.callbacks["Far:7"]=[&](auto s,auto,auto,const auto& p){
    if(s=="Q"&&p=="side")side++;
    if(s=="P"&&p=="load")prior++;
 };
 auto send=[&](double t,std::string src,std::string dst,std::string p,bool near){
    f.frame(t,pins(near?0:2000,0));f.w.b.OnMessage({src,dst,p});
    f.w.b.DispatchMessages();
    assert(f.w.b.incomingMsgs.empty());
 };
 send(.125,"Q","Far","side",true);
 if(mode==2)send(tau-.25,"P","Far","load",true);
 send(tau,"P","Base",std::to_string(lane),mode!=1);
 std::cout<<std::setprecision(17)<<got<<" "<<arrival<<" "<<side<<" "<<prior<<" "
          <<f.w.state("P").bytes_sent_this_epoch<<std::endl;
}
