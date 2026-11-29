#include <cstdint>
#include "parent_extended.inc"
#include <type_traits>
#define IGN_PROFILE(x) do {} while(false)
namespace msgs=ignition::msgs;
namespace ignition::msgs {
  using Time = Header;
  void Set(Pose* p,const math::Pose3d& x){p->x=x.x;}
}
template<class T> T convert(int s){return {s};}
using Entity=uint64_t;
struct UpdateInfo{int simTime;};
namespace components {
  struct Model{}; struct Link{}; struct Visual{}; struct Light{};
  template<class T> struct DataComp {T x; const T& Data()const{return x;}};
  using Name=DataComp<std::string>;
  using Pose=DataComp<ignition::math::Pose3d>;
  using ParentEntity=DataComp<Entity>;
  using Static=DataComp<bool>;
}
struct EntityComponentManager{
  struct Row{Entity id; components::Name name; components::Pose pose;};
  std::vector<Row> models,links;
  template<class Class,class... Unused,class F>
  void Each(F k)const {
    if constexpr(std::is_same_v<Class,components::Model>){
      const components::Static moved{false};
      for(const auto& o:models)if(!k(o.id,nullptr,&o.name,&o.pose,&moved))break;
    }else if constexpr(std::is_same_v<Class,components::Link>){
      const components::ParentEntity parent{0};
      for(const auto& o:links)if(!k(o.id,nullptr,&o.name,&o.pose,&parent))break;
    }
  }
  template<class T> const T* Component(Entity)const {static const T x{false};return &x;}
};
struct Publisher{
  bool connected;
  std::vector<msgs::Pose_V> rows;
  bool HasConnections()const{return connected;}
  void Publish(const msgs::Pose_V& x){rows.push_back(x);}
};
struct SceneBroadcasterPrivate{
  Publisher posePub{true,{}},dyPosePub{false,{}};
  void PoseUpdate(const UpdateInfo&,const EntityComponentManager&);
};
#include "scene.inc"

struct Binding {Entity model; int epoch; int effective;};
struct Admitted {bool qualifies; double x;};
Admitted qualify(const msgs::Pose_V& msg,const Binding& b,int captureEpoch,int deadline){
  // The epoch/binding metadata is external to the Pose_V payload and
  // belongs to the exact publisher capture, not a receiver's annotation.
  if(b.epoch!=captureEpoch||msg.h.secs<b.effective||msg.h.secs>deadline)return {false,0};
  const msgs::Pose* picked=nullptr;
  for(const auto& row:msg.v)if(row.id==b.model){
    if(picked)return {false,0};
    picked=&row;
  }
  if(!picked || picked->name()!="A")return {false,0};
  return {true,picked->x};
}
int main(){
  constexpr Entity old=15,valid=27,link=31,target=18;
  std::vector<std::tuple<bool,double,double>> exports;
  for(bool fresh:{false,true}){
    SceneBroadcasterPrivate s;
    World w;w.reg("A");w.reg("B");
    s.PoseUpdate({10},{{{old,{"A"},{{37}}},{target,{"B"},{{10}}}},{}});
    const auto prior=s.posePub.rows.back();
    w.batch(prior.h.secs,prior.v);
    auto retired=w.p.broker.team->at("A");
    w.drop("A");w.reg("A");
    assert(retired!=w.p.broker.team->at("A"));
    EntityComponentManager e;
    if(fresh)e.models.push_back({valid,{"A"},{{37}}});
    e.models.push_back({target,{"B"},{{20}}});
    s.PoseUpdate({20},e);
    const auto live=s.posePub.rows.back();
    w.batch(live.h.secs,live.v);
    const auto done=w.diagnostic();
    const auto& state=w.p.broker.team->at("A")->rf_state;
    exports.emplace_back(done.paid,state.pose.x,state.update_stamp);
    assert(done.paid && state.pose.x==37 && state.update_stamp==20);
    const Binding b{valid,4,20};
    const auto ok=qualify(live,b,4,20);
    assert(ok.qualifies==fresh);
    if(fresh)assert(ok.x==37);
    assert(!qualify(prior,b,4,20).qualifies);
    assert(!qualify(live,b,3,20).qualifies);
    assert(!qualify(live,b,4,19).qualifies);
  }
  assert(exports[0]==exports[1]);
  SceneBroadcasterPrivate s;
  World w;w.reg("A");w.reg("B");
  s.PoseUpdate({20},{{{valid,{"A"},{{37}}},{target,{"B"},{{20}}}},
                      {{link,{"A"},{{65}}}}});
  const auto m=s.posePub.rows.back();
  assert(m.v.size()==3 && m.v[0].id==valid && m.v.back().id==link);
  w.batch(m.h.secs,m.v);
  assert(w.diagnostic().paid);
  assert(w.p.broker.team->at("A")->rf_state.pose.x==65);
  const auto actual=qualify(m,{valid,4,20},4,20);
  assert(actual.qualifies && actual.x==37);
  std::vector<msgs::Pose_V> narrowed;
  for(Entity e:{valid,valid+(uint64_t{1}<<32)}){
    SceneBroadcasterPrivate publisher;
    publisher.PoseUpdate({21},{{{e,{"A"},{{37}}}},{}});
    narrowed.push_back(publisher.posePub.rows.back());
  }
  for(const auto& q:narrowed){
    assert(q.v.size()==1 && q.v[0].id==valid && q.v[0].n=="A" && q.v[0].x==37 && q.h.secs==21);
    assert(qualify(q,{valid,4,20},4,21).qualifies); // only sound subject to a no-narrowing premise
  }
  std::cout<<"Pinned schema witness: two 64-bit entity IDs can produce identical 32-bit pose IDs. The fixture does not model allocator reachability at that width.\n";
  std::cout<<"Gazebo 4.0 PoseUpdate emits entity IDs and a batch capture stamp. Native SubT drops both per-name provenance and the distinction between same-named model and link.\n";
}
