#include <chrono>
#include <cstdint>
#include <type_traits>
#include <unordered_set>
#include <condition_variable>
#include "parent_extended.inc"
#define IGN_PROFILE(x) do {} while(false)
namespace msgs=ignition::msgs;
namespace ignition::msgs {
  using Time=Header;
  void Set(Pose* p,const math::Pose3d& x){p->x=x.x;}
  struct SerializedComponent {uint64_t type=0;std::string data;
    void set_type(uint64_t t){type=t;}
    uint64_t TypeId()const{return type;} void set_component(std::string s){data=std::move(s);}
    auto operator==(const SerializedComponent& rhs) const {return type==rhs.type&&data==rhs.data;}
  };
  struct SerializedEntityMap {
    uint64_t id=0; bool remove=false;
    std::map<uint64_t,SerializedComponent> comp;
    void set_id(uint64_t i){id=i;} void set_remove(bool y){remove=y;}
    auto* mutable_components(){return &comp;}
  };
  struct SerializedStateMap {std::map<uint64_t,SerializedEntityMap> e;
    auto* mutable_entities(){return &e;}
  };
  struct StepState {int t=0; SerializedStateMap state;
    void Clear(){t=0;state={};}
    int* mutable_stats(){return &t;}
    auto* mutable_state(){return &state;}
  };
  struct UInt32_V {
    std::vector<uint32_t> ids;
    UInt32_V *mutable_data(){return this;}
    void Add(uint32_t id){ids.push_back(id);}
  };
}
template<class T>T convert(int s){return {s};}
template<class T>struct identity{using type=T;};
using Entity=uint64_t;
using ComponentId=uint64_t;
using ComponentTypeId=uint64_t;
using ComponentTypeKey=std::vector<ComponentTypeId>;
using ComponentKey=std::pair<ComponentTypeId,ComponentId>;
struct UpdateInfo{int simTime;std::chrono::steady_clock::duration dt{};};
void set(int* field,const UpdateInfo& i){*field=i.simTime;}
namespace components {
  struct BaseComponent{uint64_t TypeId()const{return 6;} void Serialize(std::ostream& s)const{s<<"fixture";}};
  struct Model{}; struct Link{}; struct Visual{}; struct Light{};
  template<class T> struct DataComp {static constexpr uint64_t typeId=6; T x; const T& Data()const{return x;}};
  using Name=DataComp<std::string>;
  using Pose=DataComp<ignition::math::Pose3d>;
  using ParentEntity=DataComp<Entity>;
  using Static=DataComp<bool>;
}
template<class T>constexpr ComponentTypeId typeId(){
  if constexpr(std::is_same_v<T,components::Model>)return 1;
  if constexpr(std::is_same_v<T,components::Link>)return 2;
  if constexpr(std::is_same_v<T,components::Visual>)return 3;
  if constexpr(std::is_same_v<T,components::Light>)return 4;
  if constexpr(std::is_same_v<T,components::Name>)return 5;
  if constexpr(std::is_same_v<T,components::Pose>)return 6;
  if constexpr(std::is_same_v<T,components::ParentEntity>)return 7;
  if constexpr(std::is_same_v<T,components::Static>)return 8;
  return 0;
}
struct EntityComponentManager;
namespace detail {
struct View {
  std::set<Entity> entities,newEntities,toRemoveEntities;
  std::map<ComponentKey,ComponentId> components;
  bool AddEntityToRemoved(Entity);
  void AddEntity(Entity,bool);
  void AddComponent(Entity,ComponentTypeId,ComponentId);
  bool RemoveEntity(Entity,const ComponentTypeKey&);
  template<class C>const C* Component(Entity e,const EntityComponentManager* m)const;
};
#include "view.inc"
}
struct EntityGraph{
  std::set<Entity> active;
  struct Vertex{Entity first;};
  std::vector<Vertex> Vertices()const {std::vector<Vertex> v;for(Entity e:active)v.push_back({e});return v;}

  void RemoveVertex(Entity e){assert(active.erase(e)==1);}
};
struct ComponentStorageBase{void RemoveAll(){} void Remove(ComponentId){};};
struct Data {
  std::mutex entityRemoveMutex;
  EntityGraph entities;
  bool removeAllEntities=false;
  std::set<Entity> toRemoveEntities;
  std::map<Entity,std::vector<ComponentKey>> entityComponents;
  std::map<ComponentTypeId,std::unique_ptr<ComponentStorageBase>> components;
  std::map<ComponentTypeKey,detail::View> views;
  std::map<int,int> descendantCache;
  std::set<ComponentKey> oneTimeChangedComponents,periodicChangedComponents;
  void SetRemovedComponentsMsgs(Entity,msgs::SerializedStateMap&)const {}

  void InsertEntityRecursive(Entity,std::set<Entity>&){assert(false);}
};
struct EntityComponentManager {
  struct Row{components::Name name;components::Pose pose;};
  std::map<Entity,Row> models;
  std::unique_ptr<Data> dataPtr=std::make_unique<Data>();
  bool HasEntity(Entity e)const{return dataPtr->entities.active.count(e);}
  bool HasNewEntities()const{return false;}
  bool IsNewEntity(Entity)const{return false;}
  bool EntityMatches(Entity e,const ComponentTypeKey&keys)const{
    return HasEntity(e)&&std::find(keys.begin(),keys.end(),typeId<components::Model>())!=keys.end();
  }
  ComponentId EntityComponentIdFromType(Entity e,ComponentTypeId)const{return e;}
  void ClearNewlyCreatedEntities(){} void ClearRemovedComponents(){} void SetAllComponentsUnchanged(){}
  bool IsMarkedForRemoval(Entity)const;
  bool HasEntitiesMarkedForRemoval()const;
  bool HasOneTimeComponentChanges()const{return false;}
  void RebuildViews();
  void RequestRemoveEntities();
  void State(msgs::SerializedStateMap&,const std::unordered_set<Entity>&,
          const std::unordered_set<ComponentTypeId>&,bool=false)const;
  void AddEntityToMessage(msgs::SerializedStateMap&,Entity,
          const std::unordered_set<ComponentTypeId>&,bool=true)const;
  const components::BaseComponent* ComponentImplementation(Entity,ComponentTypeId)const{
    static const components::BaseComponent c;return &c;
  }

  void UpdateViews(Entity);
  void RequestRemoveEntity(Entity,bool);
  void ProcessRemoveEntityRequests();
  template<class T> const T* Component(Entity)const{static T item{false};return &item;}
  template<class C> const C* selected(Entity e)const{
    if constexpr(std::is_same_v<C,components::Name>)return &models.at(e).name;
    else if constexpr(std::is_same_v<C,components::Pose>)return &models.at(e).pose;
    else if constexpr(std::is_same_v<C,components::Static>)return Component<C>(e);
    else {static const C item{};return &item;}
  }
  template<class... C> detail::View& FindView() const {
    const ComponentTypeKey keys{typeId<C>()...};
    auto [it,wasNew]=dataPtr->views.try_emplace(keys);
    if(wasNew)
      for(Entity e:dataPtr->entities.active)if(EntityMatches(e,keys)){
        it->second.AddEntity(e,false);
        if(IsMarkedForRemoval(e))it->second.AddEntityToRemoved(e);
      }
    return it->second;
  }
  template<class... C> void Each(typename identity<std::function<bool(const Entity&, const C*...)>>::type) const;
  template<class... C> void EachRemoved(typename identity<std::function<bool(const Entity&, const C*...)>>::type) const;
  void model(Entity id,const std::string& name,double x) {models.emplace(id,Row{{name},{{x}}});dataPtr->entities.active.insert(id);dataPtr->entityComponents[id].push_back({6,id});dataPtr->components.try_emplace(6,std::make_unique<ComponentStorageBase>());}
};
template<class C>const C* detail::View::Component(Entity e,const EntityComponentManager* m)const{return m->selected<C>(e);}
#include "ecm.inc"
#include "each.inc"

template<class Msg>struct Publisher {
  bool connected;
  std::vector<Msg> sent;
  std::vector<char>* order=nullptr;
  char kind='?';
  bool HasConnections()const{return connected;}
  void Publish(const Msg& msg){sent.push_back(msg);if(order)order->push_back(kind);}
};
using SceneGraphType=int;
void RemoveFromGraph(Entity,SceneGraphType&) {}
struct SceneBroadcasterPrivate{
  Publisher<msgs::Pose_V> posePub{true,{}},dyPosePub{false,{}};
  Publisher<msgs::UInt32_V> deletionPub{true,{}};
  Publisher<msgs::StepState> statePub{true,{}};
  msgs::StepState stepMsg;
  std::chrono::system_clock::time_point lastStatePubTime{};
  std::chrono::system_clock::duration statePublishPeriod{};
  bool stateServiceRequest=false;
  std::condition_variable stateCv;

  std::mutex graphMutex;
  SceneGraphType sceneGraph=0;
  void SceneGraphAddEntities(const EntityComponentManager&){}
  void PoseUpdate(const UpdateInfo&,const EntityComponentManager&);
  void SceneGraphRemoveEntities(const EntityComponentManager&);
};
struct SceneBroadcaster{std::unique_ptr<SceneBroadcasterPrivate> dataPtr=std::make_unique<SceneBroadcasterPrivate>();
  void PostUpdate(const UpdateInfo&,const EntityComponentManager&);};
#include "scene.inc"
#include "post.inc"
struct Level {void UpdateLevelsState(){}};
struct SimulationRunner {
  EntityComponentManager entityCompMgr;
  SceneBroadcaster publisher;
  UpdateInfo currentInfo{};
  std::unique_ptr<Level> levelMgr=std::make_unique<Level>();
  std::chrono::steady_clock::time_point prevUpdateRealTime;
  int pendingSimIterations=0;
  bool networkMgr=false;
  void PublishStats(){} void ProcessSystemQueue(){}
  void UpdateSystems(){publisher.PostUpdate(currentInfo,entityCompMgr);}
  void ProcessMessages(){} // no world-control requests in this test.
  bool Paused()const{return false;} void SetPaused(bool){}
  void Step(const UpdateInfo&);
};
#include "step.inc"

using PoseRow=std::tuple<std::string,uint32_t,double>;
using StateRow=std::tuple<uint64_t,uint64_t,bool,std::map<uint64_t,msgs::SerializedComponent>>;
struct Outcome{std::vector<PoseRow> view;std::vector<StateRow> full;
  int stamp;bool admitted;unsigned notices;bool flagged;};
Outcome run(int retirement) {
  constexpr Entity A=27,B=31,C=32;
  SimulationRunner w; auto& e=w.entityCompMgr; auto& d=*w.publisher.dataPtr;
  e.model(A,"A",37);e.model(B,"B",13);e.model(C,"C",4);
  w.Step({19}); // warm native views before marking so actual UpdateViews acts on them
  assert(d.deletionPub.sent.empty());
  std::vector<char> order;
  d.posePub.order=&order;d.posePub.kind='p';
  d.deletionPub.order=&order;d.deletionPub.kind='d';
  d.statePub.order=&order;d.statePub.kind='s';
  if(retirement==1)e.RequestRemoveEntity(A,false);
  if(retirement==2)e.RequestRemoveEntities();
  assert(e.IsMarkedForRemoval(A)==bool(retirement)&&e.HasEntity(A));
  d.stateServiceRequest=true; // request full state in all arms
  w.Step({20});
  assert(order==(retirement?std::vector<char>{'p','d','s'}:std::vector<char>{'p','s'}));
  const auto& frame=d.posePub.sent.back();
  const auto& state=d.statePub.sent.back();
  assert(state.t==20&&state.state.e.size()==3);
  for(const auto& [id,row]:state.state.e){assert(id==row.id && row.comp.size()==1);}
  Outcome result{{},{},frame.h.secs,e.HasEntity(A),unsigned(d.deletionPub.sent.size()), state.state.e.at(A).remove};
  assert(result.admitted==!retirement);
  if(retirement==1)assert(d.deletionPub.sent.back().ids==std::vector<uint32_t>{A});
  if(retirement==2)assert((d.deletionPub.sent.back().ids==std::vector<uint32_t>{A,B,C}));
  for(const auto& p:frame.v)result.view.emplace_back(p.n,p.id,p.x);
  for(const auto& [id, row]:state.state.e)result.full.emplace_back(id,row.id,row.remove,row.comp);
  assert(result.view.size()==3 && std::get<1>(result.view[0])==A);

  // Independence is claimed only for local A retirement, not world-wide removal.
  if(retirement!=2){
    World radio;radio.reg("A");radio.reg("B");radio.reg("C");
    auto& b=radio.p.broker;
    assert(b.Bind("C","C:7"));
    b.incomingMsgs.push_back({"B","C","diagnostic"});
    radio.p.OnPose(frame);
    assert(b.incomingMsgs.empty()&&b.node.delivered.size()==1&&b.rf_attempts==1);
    assert(std::get<1>(b.node.delivered[0])=="diagnostic");
  }
  return result;
}
int main(){
  const auto a=run(0),b=run(1),all=run(2);
  assert(a.view==b.view && a.stamp==b.stamp && a.stamp==20);
  assert(a.admitted && !b.admitted && a.notices==0 && b.notices==1);
  assert(a.view==all.view && a.stamp==all.stamp && !all.admitted && all.notices==1);
  assert(!a.flagged && b.flagged && !all.flagged);
  assert(a.full!=b.full && a.full==all.full);

  std::cout<<"Matched qualified capture at tick 20; native publication precedes native deletion notice and state, then the runner removes the marked model.\n";
  std::cout<<"Both local-change broker diagnostics pay once; effect-cut existence differs while the historical pose remains valid.\n";
  std::cout<<"Native StateMap flags an explicitly queued single-name removal but not the remove-all shortcut; the modeled native deletion list contains the marked models in both cases.\n";
}
