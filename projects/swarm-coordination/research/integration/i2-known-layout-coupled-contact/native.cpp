#include <array>
#include <fstream>
#define main inherited
#include "staged_replay.inc"
#undef main
int main(){
 const std::array<uint64_t,5> ids{18,39,16,13,42};
 const std::array<Point,5> p{Point{100,-25,0},Point{50,25,0},Point{100,100,0},Point{100,50,0},Point{100,75,0}};
 std::ifstream in("distances.tsv");double d[5][5];for(auto& a:d)for(auto& b:a)assert(in>>b);
 // Obtain ordinary native sample at each queried point, separately
 // recording the path property consumed by the authored gateway restriction.
 for(bool outage:{false,true})for(int q:{2,4})for(int a:{0,3,4})for(int b:{0,3,4}){
   if((a&&a!=b)||(outage&&(a==4||b==4)))continue;
   World w(256);auto& tr=w.tracker;auto& m=*tr.visibilityModel;auto& t=m.visibilityTable;
   m.defaultRangeConfig.max_range=72.;m.defaultRangeConfig.scaling_factor=.55;
   for(unsigned i=0;i<ids.size();++i){
     t.vertices.emplace(std::make_tuple(int32_t(p[i].x),int32_t(p[i].y),int32_t(p[i].z)),ids[i]);
     t.visibilityGraph.vertices.emplace(ids[i],0);
     for(unsigned j=0;j<ids.size();++j)t.visibilityGraph.projected[ids[i]][ids[j]]={d[i][j],0};
   }
   t.PopulateVisibilityInfo();
   for(const auto& id:{"P","Q"}){
     auto& cfg=w.b.team->at(id)->radio;cfg.default_tx_power=80;
     cfg.pathloss_f=[&, reporter=std::string(id)=="Q"](double watts,auto& x,auto& y,bool& used){
       auto projected=m.ComputeReceivedPower(watts,x,y,used);
       if(outage&&reporter&&!used)projected.mean=-std::numeric_limits<double>::infinity();
       return projected;
     };
   }
   w.b.pose_update_f=[&](auto id){return std::make_tuple(true,Pose{id=="Base"?p[1]:(id=="P"?p[0]:p[q])},now);};
   std::string payload;
   w.app.callbacks["Base:7"]=[&](auto source,auto,auto,auto bytes){payload=bytes;assert(source=="P"||source=="Q");++w.recv;};
   auto place=[&](int i){if(i){tr.poses["probe__breadcrumb__1__static__"]=Pose{p[i]};tr.UpdateIfNewBreadcrumbs();}};
   place(a);auto d1=w.send("P","Base",1,1.);
   assert((payload.size()==1)==d1);
   if(!a)place(b);
   payload.clear();auto res=t.Cost(p[q],p[1]);
   // Execute the actual native broker dispatch with the exact named report.
   const std::string report="Q:371";
   now=2.;
   w.b.incomingMsgs.push_back({"Q","Base",report});
   w.b.DispatchMessages();
   assert(payload.empty()||payload==report);
   auto r=w.b.incomingMsgs.empty();assert(r);
   std::cout<<outage<<' '<<ids[q]<<' '<<(a?ids[a]:0)<<' '<<(b?ids[b]:0)<<' '<<d1<<' '<<(!payload.empty())<<' '<<res.route.size()<<'\n';
 }
}
