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
 for(I release:{85,86,87,88})for(bool lateral:{false,true})for(bool readAvailable:{false,true})
 for(const std::string message:{"grant","other","lost"})
 for(const std::string arm:{"guard","direct"}){
   Courier courier(false);assert(!gateSurfaceScan(false)&&courier.go(alt,30));
   courier.committed=true;
   assert(beaconFromRelay(courier.body,false));
   const int q=4;
   const double acceptAt=60.;
   const Pt location=centered;
   Device relay(location,release);
   const Point relayPose{100.,50.,0.};
   bool outage=true;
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
   // Existing independent owner on a fixed radio sample. The role's
   // authenticated association is a fixture premise, not a MAC scheme.
   auto maint=std::make_shared<TeamNode>(*w.b.team->at("Q"));maint->name="Maint";
   maint->radio.pathloss_f=[&](double watts,auto& x,auto& y,bool& used){
      auto signal=m.ComputeReceivedPower(watts,x,y,used);
      if(message=="lost")signal.mean=-std::numeric_limits<double>::infinity();
      return signal;
   };
   w.b.team->emplace("Maint",maint);
   w.b.pose_update_f=[&](auto id){
     // Q has no more radio custody after the report. Its ongoing body is
     // not fed to this projected broker; Maint is at the fixed device site.
     return std::make_tuple(true,Pose{id=="Base"?p[1]:(id=="P"?p[0]:p[q])},now);
   };
   std::string payload;
   bool authorized=false, maintenanceArrived=false;
   w.app.callbacks["Base:7"]=[&](auto source,auto,auto,auto bytes){
     if(source=="Maint"){
       maintenanceArrived=true;
       if(bytes=="U:13!" && now==double(release))authorized=relay.withdraw(release);
       return;
     }
     assert(source=="P"||source=="Q");
     if(source=="Q" && now!=acceptAt)return;
     payload=bytes;++w.recv;
   };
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
   assert(w.b.team->erase("Q")==1 && w.b.endpoints.erase("Q:7")==1); // no old fixed pose query after physical departure
   // Execute ordinary authorized topic; merely delivering another
   // kind of application data does not grant physical effect.
   now=double(release);
   w.b.incomingMsgs.push_back({"Maint","Base",message=="other"?"M:13!":"U:13!"});
   w.b.DispatchMessages();
   assert(w.b.incomingMsgs.empty());
   assert(maintenanceArrived==(message!="lost"));
   assert(authorized==(message=="grant"));
   const Rat readAt(175,2); // last useful local decision inside a safe prefix
   std::vector<Knot> prefix=lateral?std::vector<Knot>{
     {60,100,75},{Rat(125,2),Rat(195,2),75},{readAt,Rat(195,2),50}
   }:std::vector<Knot>{
     {60,100,75},{65,100,75},{readAt,100,Rat(105,2)}
   };
   assert(verifyPath(relay,prefix,false));
   Rat seenDistance=0;
   if(readAvailable){
      // Stationary/far or shifted/near square device observed locally.
      // All possible device states are within the declared six-unit
      // L-infinity sensor range, no occlusion in authored rectangle.
      assert(absrat(relayX(relay,readAt)-prefix.back().x)<=6);
      assert(absrat(Rat(50)-prefix.back().y)<=6);
      seenDistance=relayX(relay,readAt)-100;
   }
   bool finish;
   if(arm=="guard"){
     finish=readAvailable && seenDistance>Rat(lateral?0:2);
   }else{
     // Independent classification by exact sampled displacement bands.
     finish=readAvailable && seenDistance>=Rat(lateral?1:5,2);
   }
   assert(finish==(message=="grant"&&readAvailable&&release<=(lateral?87:85)));
   if(finish){
     prefix.push_back({90,100,50});
     assert(verifyPath(relay,prefix));
   }else{
     // No credit for the exact refuge. Stay at the certified prefix.
     prefix.push_back({90,prefix.back().x,prefix.back().y});
     assert(verifyPath(relay,prefix,false));
   }
   assert((prefix.back().x==100&&prefix.back().y==50)==finish);
   std::cout<<release<<' '<<lateral<<' '<<readAvailable<<' '<<message<<' '<<arm
            <<' '<<d1<<' '<<(payload==report)<<' '<<maintenanceArrived<<' '
            <<authorized<<' '<<seenDistance.n<<' '<<seenDistance.d<<' '<<finish<<'\n';

 }
}
