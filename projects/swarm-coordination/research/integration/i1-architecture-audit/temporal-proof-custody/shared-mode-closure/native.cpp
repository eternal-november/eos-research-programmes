#include "scope.cpp"
#include "enqueue.inc"
#include <iomanip>
int main(int argc,char** argv){

 assert(argc==3);
 Fixture f(std::stoi(argv[1]));
 int k=std::stoi(argv[2]);
 assert(k>0 && k<=512);
 std::vector<std::string> names={"IndependentIn","IndependentOut"};
 for(int i=0;i<k;++i)for(const auto &prefix: {"Old","Cue","Return","Bank"})
   names.push_back(std::string(prefix)+std::to_string(i));
 for(const auto &name:names){
    auto p=std::make_shared<TeamNode>();p->name=name;
    p->radio=f.w.b.team->at("P")->radio;f.w.b.team->emplace(name,p);
 }
 std::string src,dst,encoded,payload,observed; double t,last=-1; int lost;
 for(auto& [id,_]:*f.w.b.team){
   f.w.b.endpoints[id+":7"]={{id}};
   f.w.app.callbacks[id+":7"]=[&](auto from,auto,auto,const auto&p){
     assert(from==src && observed=="-" && p==payload); observed=encoded;
   };
 }
 while(std::cin>>t>>src>>dst>>encoded>>lost){
   assert(t>last && encoded.size()%2==0);last=t;observed="-";payload.clear();
   for(size_t i=0;i<encoded.size();i+=2)
     payload+=static_cast<char>(std::stoi(encoded.substr(i,2),nullptr,16));
   std::vector<Frame::Marker> q;
   for(const auto& it:*f.w.b.team)q.push_back({it.first,{{it.first==src&&lost ? 2000 : 0}}});
   f.frame(t,q);
   f.w.b.OnMessage({src,dst,payload});f.w.b.DispatchMessages();
   assert(f.w.b.incomingMsgs.empty());
   const auto &tx=f.w.state(src).bytes_sent, &rx=f.w.state(dst).bytes_received;
   const bool paidTx=!tx.empty() && tx.back().first==t && tx.back().second==payload.size();
   const bool paidRx=!rx.empty() && rx.back().first==t && rx.back().second==payload.size();
   assert((observed!="-")==paidRx);
   std::cout<<paidTx<<" "<<paidRx<<" "<<observed<<" "<<f.w.state(src).bytes_sent_this_epoch<<" "
            <<f.w.state(dst).bytes_received_this_epoch<<std::endl;
 }
}
