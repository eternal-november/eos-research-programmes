#include <array>
#include <fstream>
#include "scene.hpp"
#define main inherited
#include "staged_replay.inc"
#undef main
int main(){
 const std::array<uint64_t,5> ids{18,39,16,13,42};
 const std::array<Point,5> p{Point{100,-25,0},Point{50,25,0},Point{100,100,0},Point{100,50,0},Point{100,75,0}};
 std::ifstream in("distances.tsv");double d[5][5];for(auto& a:d)for(auto& b:a)assert(in>>b);
 for(double lostAt:{-1.,57.875,58.,58.125})
 for(double readDelay:{0.,.125,.250})
 for(const std::string arm:{"hold_only","qualified","direct","uniform"}){
   Courier courier(false);
   assert(!gateSurfaceScan(false)&&courier.go(alt,30));
   courier.committed=true;
   assert(beaconFromRelay(courier.body,false));
   assert(!courier.go(inspection,59));
   const int q=4;
   const double acceptAt=60.;
   bool outage=false;
   double installed=-1.;
   bool heard=false;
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
   const auto d1=w.send("P","Base",1,30.);
   assert(d1&&payload.size()==1);
   auto activate=[&](double t){assert(t>30.&&t<=acceptAt);now=t;place(3);installed=t;};
   if(arm=="uniform")activate(33.);
   // Source-owned gateway changes after the previous observation; the
   // receipt path uses the updated actual state independently of feedback.
   if(lostAt>=0.){
      now=lostAt;outage=true;
      if(lostAt+readDelay<=acceptAt){
        now=lostAt+readDelay;heard=outage;
        if(arm=="qualified" && heard && now+2.<=acceptAt)activate(now+2.);
        if(arm=="direct"){
          // Latest admissible start from finishing cut, same interface.
          if(heard && now<=acceptAt-2.)activate(now+2.);
        }
      }
   }
   payload.clear(); const std::string report="Q:371";
   now=acceptAt;
   w.b.incomingMsgs.push_back({"Q","Base",report});w.b.DispatchMessages();
   assert(w.b.incomingMsgs.empty()&&(payload.empty()||payload==report));
   const bool paid=payload==report;
   assert(paid==(!outage||installed>=0.));
   assert(courier.body==alt && courier.committed);
   courier.committed=false;courier.tick=60.;
   assert(courier.go(south,90));
   std::cout<<lostAt<<' '<<readDelay<<' '<<arm<<' '<<heard<<' '
            <<installed<<' '<<d1<<' '<<paid<<' '<<courier.body.x<<' '<<courier.body.y<<'\n';

 }
}
