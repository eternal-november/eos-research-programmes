#include "scope.cpp"
#include "enqueue.inc"
int main(int n,char**a){
 assert(n==6);
 int m=std::stoi(a[1]),generation=std::stoi(a[2]),shared=std::stoi(a[3]);
 int cap=std::stoi(a[4]),drop=std::stoi(a[5]);
 Fixture f(cap);
 int mark=-1,scope=-1,old=0,side=0;
 std::string request="-";
 f.w.b.endpoints["J:7"]={{"J"}};
 f.w.app.callbacks["J:7"]=[&](auto src,auto,auto,const auto&p){if(src=="Q")request=p;};
 std::string route=shared?"Far":"Base";
 f.w.app.callbacks["Base:7"]=[&](auto src,auto,auto,const auto&p){
    if(src=="P"&&p.size()==1){mark=(p[0]-'0')&1;scope=(p[0]-'0')>>1;}
 };
 f.w.app.callbacks["Far:7"]=[&](auto src,auto,auto,const auto&p){
    if(src=="Q"&&p=="side")side++;
    if(src=="P"&&p.size()==1){mark=(p[0]-'0')&1;scope=(p[0]-'0')>>1;}
 };
 f.w.app.callbacks["Q:7"]=[&](auto src,auto,auto,const auto&p){
    if(src=="J"&&p=="owed")old++;
 };
 auto send=[&](double t,std::string s,std::string d,std::string v,bool blocked){
    f.frame(t,pins(blocked?2000:0,0));f.w.b.OnMessage({s,d,v});
    f.w.b.DispatchMessages();assert(f.w.b.incomingMsgs.empty());
 };
 send(.0625,"Q","Far","side",false);
 send(.125,"J","Q","owed",false);
 send(.25,"P",route,std::to_string(generation*2+m),drop);
 std::cout<<mark<<" "<<scope<<" "<<old<<" "<<side<<" "
          <<f.w.state("P").bytes_sent_this_epoch<<std::endl;
  std::string next;assert(bool(std::cin>>next));
  if(next!="-")send(1.5,"Q","J",next,false);
  std::cout<<request<<" "<<old<<" "<<side<<std::endl;
}
