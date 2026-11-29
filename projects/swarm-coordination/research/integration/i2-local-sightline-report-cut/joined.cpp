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
 for(bool shutter:{false,true})for(bool outage:{false,true})
 for(bool restage:{false,true})for(const std::string arm:{"hold","direct","bare","uniform","late_slack","late_tight","early_slot"}){
   Courier courier(shutter);
   const auto learned=gateSurfaceScan(shutter);
   assert((!clear(inspection,alt,shutter))==learned);
   if(!learned)assert(courier.go(alt,30));
   else assert(courier.go(inspection,30));
   if((arm=="hold"||arm=="direct")&&courier.body==alt)courier.committed=true;
   auto read=[&](){return beaconFromRelay(courier.body,shutter);};
   const int atIndependentCut=courier.body==alt?4:2;
   const bool first=read();
   assert(first==!shutter);
   auto reenter=[&](){
      if(restage&&courier.body==alt){
        assert(courier.go(inspection,59)==!courier.committed);
      }
   };
   bool near=false; int placementTenths=-1;
   if(arm=="late_slack"||arm=="late_tight"){
      // The after-restaging sample is available only with a sufficiently
      // late activation cut. This measures ordering, not propagation.
      if(arm=="late_tight"){
        near=outage||!first;
        if(near)placementTenths=330;
      }
      reenter();
      if(arm=="late_slack"){
        near=outage||!read();
        if(near)placementTenths=595;
      }else if(!near && (outage||!read())){
        // Fresh local absence comes at 59, but a two-second deployment
        // would take effect at 61, after the scoped report deadline.
        placementTenths=610;
      }
   }else{
      if(arm=="uniform")near=true;
      else if(arm=="direct"){
        // Direct policy uses only the same two view bits; enumerate the
        // declared source-graph certificate instead of coordinate access.
        const std::array<bool,4> masks{true,false,true,true};
        near=masks[2*int(outage)+int(first)];
      }else near=outage||!first;
      if(near)placementTenths=330;
      if(arm!="early_slot")reenter();
   }
   const int q=courier.body==alt?4:2;
   const double acceptAt=arm=="early_slot"?34.:60.;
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
   w.b.pose_update_f=[&](auto id){return std::make_tuple(true,Pose{id=="Base"?p[1]:(id=="P"?p[0]:p[now==30.?atIndependentCut:q])},now);};
   std::string payload;
   w.app.callbacks["Base:7"]=[&](auto source,auto,auto,auto bytes){payload=bytes;assert(source=="P"||source=="Q");++w.recv;};
   auto place=[&](int i){if(i){tr.poses["probe__breadcrumb__1__static__"]=Pose{p[i]};tr.UpdateIfNewBreadcrumbs();}};
   // D is actually accepted before the near relay can change its route.
   const auto d1=w.send("P","Base",1,30.);
   assert(d1&&payload.size()==1);
   if(near){
      assert(placementTenths>300&&placementTenths<=600);
      now=double(placementTenths)/10.;
      place(3);
   }else assert(placementTenths==-1||placementTenths>600);
   payload.clear();
   const std::string report="Q:371";
   now=acceptAt;
   w.b.incomingMsgs.push_back({"Q","Base",report});w.b.DispatchMessages();
   assert(w.b.incomingMsgs.empty()&&(payload.empty()||payload==report));
   const bool paid=payload==report;
   const auto shouldPay=near||(!outage&&q==4);
   assert(paid==shouldPay);
   bool unrepaired=restage&&!shutter&&!outage&&(arm=="bare"||arm=="late_tight");
   assert(paid==!unrepaired);
   const auto depart=courier.body;
   courier.committed=false;
   if(arm=="early_slot"){courier.tick=34;reenter();}
   const bool performedReturn=restage && !shutter && courier.body==inspection;
   auto refuge=courier.body==alt?south:north;
   courier.tick=60;
   assert(courier.go(refuge,90));
   std::cout<<shutter<<' '<<outage<<' '<<restage<<' '<<arm<<' '<<first<<' '
            <<near<<' '<<ids[q]<<' '<<d1<<' '<<paid<<' '
            <<depart.x<<' '<<depart.y<<' '<<courier.body.x<<' '<<courier.body.y<<' '<<placementTenths<<' '<<acceptAt<<' '<<performedReturn<<'\n';

 }
}
