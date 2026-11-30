#include "scope.cpp"
#include "enqueue.inc"
#include "bind.inc"

int main(int argc,char** argv){
 assert(argc==5);
 int x=std::stoi(argv[1]),y=std::stoi(argv[2]),qual=std::stoi(argv[3]),stage=std::stoi(argv[4]);
 Fixture f(4);
 for(std::string n:{"A","B","Xr","Yr","Load","Side","R0","R1"}){
    auto p=std::make_shared<TeamNode>();p->name=n;p->radio=f.w.b.team->at("P")->radio;
    assert(f.w.b.team->emplace(n,p).second);
 }
 for(auto [addr,label]:std::vector<std::pair<std::string,std::string>>{
   {"Xr","x"},{"Yr","y"},{"Load","load"},{"Side","side"},{"Base","old"},{"R0","r0"},{"R1","r1"}})
   assert(f.w.b.Bind(addr,label+":7"));
 int xrx=0, yrx=0, old=0, side=0, load=0,target=0;
 for(auto [s,out]:std::vector<std::pair<std::string,int*>>{
   {"x",&xrx},{"y",&yrx},{"old",&old},{"side",&side},{"load",&load},{"r0",&target},{"r1",&target}})
   f.w.app.callbacks[s+":7"]=[out](auto,auto,auto,const auto&){assert(*out==0);++*out;};
 auto frame=[&](double t){
    auto z=pins(0,0);z.push_back({"Q",{{0}}});
    for(auto n:{"A","B","Load","Side"})z.push_back({n,{{0}}});
    z.push_back({"Xr",{{x&&qual?0:2000}}});z.push_back({"Yr",{{y?0:2000}}});
    z.push_back({"R0",{{x==y?0:2000}}});z.push_back({"R1",{{x!=y?0:2000}}});
    f.frame(t,z);
 };
 auto send=[&](std::string src,std::string dst,std::string body){
    f.w.b.OnMessage({src,dst,body});f.w.b.DispatchMessages();
    assert(f.w.b.incomingMsgs.empty());};
 frame(.05);send("Far","side","side");
 frame(.18);send("A","load","due");
 frame(.25);send("A","x","?");
 std::cout<<(f.w.state("A").bytes_sent_this_epoch-3)<<" "<<xrx<<" "<<qual<<" "<<load<<std::endl;
 std::string second;assert(bool(std::cin>>second));assert(second=="none"||second=="A"||second=="B");
 frame(.375);
 unsigned ch=0;
 if(second!="none"){
    unsigned before=f.w.state(second).bytes_sent_this_epoch;
    send(second,"y","?");
    ch=f.w.state(second).bytes_sent_this_epoch-before;
 }
 std::cout<<ch<<" "<<yrx<<std::endl;
 std::string owner;assert(bool(std::cin>>owner));assert(owner=="P"||owner=="Q");
 frame(.5);send(owner,"old","owed");
 if(stage>=0){frame(2.5);send("J",stage?"r1":"r0","work");}
 std::cout<<ch<<" "<<yrx<<" "<<old<<" "<<side<<" "<<target<<" "
          <<f.w.state("A").bytes_sent_this_epoch<<" "<<f.w.state("B").bytes_sent_this_epoch<<std::endl;
}
