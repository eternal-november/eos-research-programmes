#include <string>
#include <vector>
#include <tuple>
#include <cstddef>
static std::vector<std::tuple<std::string,std::string,std::string>> touches,delivered;
static std::string delivery_address;
static std::size_t row_scans,client_scans,wiped_rows,wiped_queue,index_writes,index_cells,index_size;
#include "scope.cpp"
#include "enqueue.inc"
#include "lifecycle.inc"
#include <iomanip>

int main(int argc,char** argv){
 assert(argc==3||argc==4);
 Fixture f(std::stoi(argv[1]));
 const unsigned n=std::stoi(argv[2]);
 auto &b=f.w.b;
 b.indexed=(argc==4&&std::string(argv[3])=="indexed");
 b.default_radio_configuration=b.team->at("P")->radio;
 f.w.app.callbacks.clear();
 b.endpoints.clear();
 // This is the installed epoch, read once by evaluators as an actual
 // snapshot. All subsequent modeled mutation paths use the native port.
 for(unsigned i=0;i<n;++i){
   auto p=std::make_shared<TeamNode>();
   p->name="Bank"+std::to_string(i);p->radio=b.default_radio_configuration;
   b.team->emplace(p->name,p);
   b.endpoints["Duty"+std::to_string(i)+":7"]={{p->name}};
 }
 b.endpoints["Independent:7"]={{"Far"}};
 b.endpoints["Archive:7"]={{"J"}};
 if(b.indexed)for(auto &[e,cs]:b.endpoints)for(auto &c:cs){ const auto inserted=b.inverse[c.address].insert(e).second; assert(inserted); ++index_size; }
 size_t seq=0,generation=0;
 std::map<std::string,size_t> incarnation;
 for(const auto &x:*b.team)incarnation[x.first]=0;
 std::string op,p,e,body;
 double t;
 while(std::cin>>op){
   if(op=="indexcost"){
      std::cout<<"index "<<index_writes<<" "<<b.inverse.size()<<" "<<index_cells<<" "<<index_size<<std::endl;
      continue;
   }
   touches.clear();delivered.clear();row_scans=client_scans=wiped_rows=wiped_queue=index_writes=index_cells=0;
   if (op=="ledger"){
      std::cin>>p;
      const auto &rf=f.w.state(p);
      std::cout<<"ledger "<<rf.bytes_sent_this_epoch<<" "<<rf.bytes_received_this_epoch<<" "<<incarnation.at(p)<<std::endl;
      continue;
   }
   if (op=="bind"){std::cin>>p>>e;b.Bind(p,e+":7");}
   else if(op=="off"){std::cin>>p;if(b.indexed)b.UnregisterIndexed(p);else b.Unregister(p);}
   else if(op=="on"){std::cin>>p;b.Register(p);}
   else if(op=="reset"){b.Reset();}
   else if(op=="snapshot"){
      std::cout<<"snap "<<b.endpoints.size()<<" "<<incarnation.size()<<" "<<seq<<" "<<generation<<"\n";
      for(const auto& [name,cs]:b.endpoints){
        std::cout<<name<<" "<<cs.size();
        for(const auto &c:cs)std::cout<<" "<<c.address;
        std::cout<<"\n";
      }
      for(const auto& [id,v]:incarnation)std::cout<<id<<" "<<v<<"\n";
      std::cout.flush();
      continue;
   }else if(op=="queue"){
      std::cin>>p>>e>>body;
      f.w.app.callbacks[e+":7"]=[](const auto&,const auto& dst,auto,const auto& bytes){
        delivered.emplace_back(delivery_address,dst,bytes);
      };
      b.OnMessage({p,e,body});
   }else if(op=="flush"){
      std::cin>>t;
      std::vector<Frame::Marker> poses;
      for(const auto& [id,_]:*b.team)poses.push_back({id,{{0}}});
      f.frame(t,poses);b.DispatchMessages();
      assert(b.incomingMsgs.empty());
   }else assert(false);
   for(const auto& [type,name,id]:touches){
      if(type=="birth")incarnation.emplace(id,seq+1);
      if(type=="retire")incarnation.erase(id);
   }
   ++seq;
   if(!touches.empty())++generation;
   std::cout<<"cut "<<seq<<" "<<generation<<" "<<row_scans<<" "<<client_scans<<" "
            <<wiped_rows<<" "<<wiped_queue<<" "<<touches.size()<<" "<<delivered.size()<<"\n";
   for(const auto& [a,b,c]:touches)std::cout<<a<<" "<<b<<" "<<c<<"\n";
   for(const auto& [a,b,c]:delivered)std::cout<<a<<" "<<b<<" "<<c<<"\n";
   std::cout.flush();
 }
}
