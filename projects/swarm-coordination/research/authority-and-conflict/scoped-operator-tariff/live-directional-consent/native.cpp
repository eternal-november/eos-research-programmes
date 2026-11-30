#include "scope.cpp"
#include "enqueue.inc"
int main(int argc,char** argv){
 assert(argc==2);
 Fixture f(std::stoi(argv[1]));
 for(std::string name:{"Side","Private"}){
    auto p=std::make_shared<TeamNode>();p->name=name;
    p->radio=f.w.b.team->at("P")->radio;f.w.b.team->emplace(name,p);
 }
 std::string src,dst,payload,observed; double t,last=-1; int lost;
 for(std::string id:{"Q","P","J","Base","Far","Private","Side"}){
   f.w.b.endpoints[id+":7"]={{id}};
   f.w.app.callbacks[id+":7"]=[&](auto from,auto,auto,const auto&p){
      assert(from==src && observed=="-" && p==payload); observed=p;
   };
 }
 while(std::cin>>t>>src>>dst>>payload>>lost){
   assert(t>last);last=t;observed="-";
   std::vector<Frame::Marker> q;
   for(const auto& it:*f.w.b.team)
      q.push_back({it.first,{{it.first==src&&lost ? 2000 : 0}}});
   f.frame(t,q);
   f.w.b.OnMessage({src,dst,payload});f.w.b.DispatchMessages();
   assert(f.w.b.incomingMsgs.empty());
   std::cout<<observed<<" "<<f.w.state(src).bytes_sent_this_epoch<<" "
            <<f.w.state(dst).bytes_received_this_epoch<<std::endl;
 }
}
