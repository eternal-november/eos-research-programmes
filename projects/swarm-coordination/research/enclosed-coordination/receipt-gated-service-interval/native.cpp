#include "scope.cpp"
#include "enqueue.inc"
int main(int n,char**a){
 assert(n==3);
 int release=std::stoi(a[1]), mode=std::stoi(a[2]);
 int cap=4;
 assert(release==0||release==1);
 Fixture f(cap);
 int side=0, old=0, issued=-1;
 f.w.app.callbacks["Base:7"]=[&](auto src,auto,auto,const auto& p){
   if(src=="P"&&p=="r")issued=int(now);
 };
 f.w.app.callbacks["Far:7"]=[&](auto src,auto,auto,const auto& p){
   if(src=="Q"&&p=="side")++side;
 };
 f.w.b.endpoints["J:7"]={{"J"}};
 f.w.app.callbacks["J:7"]=[&](auto src,auto,auto,const auto& p){if(src=="P"&&p=="load")++old;};
 auto send=[&](double t,std::string src,std::string dst,std::string pay,bool near){
    f.frame(t,pins(near?0:2000,0));
    f.w.b.OnMessage({src,dst,pay});f.w.b.DispatchMessages();
    assert(f.w.b.incomingMsgs.empty());
 };
 // Different receiver and sender for diagnostic; identical side service
 // in every coupled schedule. 'No ready' is not permission to erase debt.
 send(.0625,"Q","Far","side",true);
 for(int t=0;t<5;++t){
    if(t==release){
       if(mode==2)send(t+.125,"P","J","load",true);
       send(t+.25,"P","Base","r",mode!=1);
    }
    std::cout<<t<<" "<<(issued==t)<<" "<<side<<" "<<old<<" "
             <<f.w.state("P").bytes_sent_this_epoch<<std::endl;
    // Feasibility controller cannot read future callback information.
    int echoed;assert(bool(std::cin>>echoed)&&echoed==t);
 }
}
