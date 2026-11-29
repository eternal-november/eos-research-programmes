#include <array>
#include <fstream>
#include "Occupancy.hpp"
#define main inherited
#include "staged_replay.inc"
#undef main
int main(){
 const std::array<uint64_t,5> ids{18,39,16,13,42};
 const std::array<Point,5> p{Point{100,-25,0},Point{50,25,0},Point{100,100,0},Point{100,50,0},Point{100,75,0}};
 std::ifstream in("distances.tsv");double d[5][5];for(auto& a:d)for(auto& b:a)assert(in>>b);
 for(const I release:{84,85,86,87,88,89})for(bool outage:{false,true})for(bool bayPermitted:{false,true})for(bool lateral:{false,true})
 for(const std::string arm:{"centered","exact_joint","resource_guard","no_release"}){
   Courier courier(false);assert(!gateSurfaceScan(false)&&courier.go(alt,30));
   courier.committed=true;
   assert(beaconFromRelay(courier.body,false));
   assert(!courier.go(inspection,59));
   const int q=4;
   const double acceptAt=60.;
   Pt location=centered;
   if(bayPermitted){
     const int limit=lateral?87:85;
     if(arm=="resource_guard" && release>limit)location=bay;
     if(arm=="exact_joint"){
       const bool centeredOkay=lateral?release<88:directFeasible(centered,release);
       if(!centeredOkay)location=bay;
     }
   }
   Device relay(location,release);
   const Point relayPose{double(relay.placed.x),double(relay.placed.y),0.};
   World w(256);auto& tr=w.tracker;auto& m=*tr.visibilityModel;auto& t=m.visibilityTable;
   m.defaultRangeConfig.max_range=72.;m.defaultRangeConfig.scaling_factor=.55;
   for(unsigned i=0;i<ids.size();++i){
     t.vertices.emplace(std::make_tuple(int32_t(p[i].x),int32_t(p[i].y),int32_t(p[i].z)),ids[i]);
     t.visibilityGraph.vertices.emplace(ids[i],0);
     for(unsigned j=0;j<ids.size();++j)t.visibilityGraph.projected[ids[i]][ids[j]]={d[i][j],0};
   }
   // New bay is an explicitly qualified in-tile radio sample for this
   // fixture. No original whole-world LUT entry is inferred.
   t.vertices.emplace(std::make_tuple(int32_t(relayPose.x),int32_t(relayPose.y),int32_t(relayPose.z)),ids[3]);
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
   auto place=[&](int i){if(i){tr.poses["probe__breadcrumb__1__static__"]=Pose{relayPose};tr.UpdateIfNewBreadcrumbs();}};
   // Physical provision (with footprint) before D, but no active route.
   now=28.;
   tr.poses["probe__breadcrumb__moving"]=Pose{relayPose};
   tr.UpdateIfNewBreadcrumbs();assert(m.rebuilds==0);
   const auto d1=w.send("P","Base",1,30.);
   assert(d1&&payload.size()==1);
   if(outage){now=59.5;relay.activate(59);tr.poses.erase("probe__breadcrumb__moving");place(3);}
   payload.clear();const std::string report="Q:371";
   now=acceptAt;w.b.incomingMsgs.push_back({"Q","Base",report});w.b.DispatchMessages();
   assert(w.b.incomingMsgs.empty()&&payload==report);
   // Physical authority is a separate source-owned release. The pose
   // witness and radio callback cannot move hardware earlier.
   if(location==centered){
      assert(!relay.withdraw(release-1));
      if(arm!="no_release")assert(relay.withdraw(release));
   }
   bool safe=fullRefuge(relay,lateral);
   const auto baseline=lateral ? dist(relay.xAt(90),100)>2 :
       directFeasible(location,arm=="no_release"?1000:release);
   assert(safe==baseline);
   // Stay put on failed exact clearance; no independent egress claim.
   courier.committed=false;courier.tick=65;
   if(safe){
     // Both trajectories were verified continuously above. The protected
     // cut includes the final body, not simply a planned waypoint.
     courier.body=south;courier.tick=deadline;
   }
   assert((courier.body==south)==safe);
   assert(safe==(location==bay||(arm!="no_release"&&release<=(lateral?87:85))));
   std::cout<<release<<' '<<outage<<' '<<bayPermitted<<' '<<lateral<<' '<<arm<<' '<<relay.active<<' '
            <<relay.placed.x<<' '<<relay.xAt(88)<<' '
            <<d1<<' '<<(payload==report)<<' '<<safe<<' '
            <<courier.body.x<<' '<<courier.body.y<<'\n';

 }
}
