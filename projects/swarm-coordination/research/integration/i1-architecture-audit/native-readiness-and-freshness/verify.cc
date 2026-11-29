#include <algorithm>
#include <cassert>
#include <deque>
#include <functional>
#include <iostream>
#include <limits>
#include <map>
#include <memory>
#include <mutex>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>

namespace ignition {
namespace math {
template<class T> struct Pose3 {T x{};};
using Pose3d=Pose3<double>;
}
namespace msgs {
struct Header {int secs=0; bool has_stamp()const{return true;}
  Header stamp()const{return *this;} int sec()const{return secs;} int nsec()const{return 0;}};
struct Pose {std::string n; double x; const std::string& name()const{return n;}};
struct Pose_V {Header h; std::vector<Pose> v;
  bool has_header()const{return true;} Header header()const{return h;}
  int pose_size()const{return static_cast<int>(v.size());} Pose pose(int i)const{return v.at(i);}};
math::Pose3d Convert(const Pose&p){return {p.x};}
}
}
namespace subt {
namespace msgs {
struct Datagram {
  std::string src,dst,payload; double rssi=0;
  std::string src_address()const{return src;} std::string dst_address()const{return dst;}
  unsigned dst_port()const{return 7;} const std::string& data()const{return payload;}
  void set_rssi(double x){rssi=x;}
};
}
}

using Pose=ignition::math::Pose3d;
struct State {Pose pose{}; double update_stamp=0;};
struct Radio {bool pathloss_f=true;};
struct TeamMember {std::string address,name; Radio radio; State rf_state;};
struct BrokerClientInfo {std::string address;};
struct Node {
  std::vector<std::tuple<std::string,std::string,double>> delivered;
  bool Request(const std::string&address,const subt::msgs::Datagram&msg){
    delivered.emplace_back(address,msg.data(),msg.rssi); return true;
  }
};
namespace subt {
namespace communication_model {
std::tuple<bool,double,bool> attempt_send(const Radio&,const State& from,
    const State& to,size_t){return {true,from.pose.x-to.pose.x,false};}
}
}
struct Broker {
  std::mutex mutex;
  using MemberMap=std::map<std::string,std::shared_ptr<TeamMember>>;
  std::shared_ptr<MemberMap> team=std::make_shared<MemberMap>();
  std::map<std::string,std::vector<BrokerClientInfo>> endpoints;
  std::deque<subt::msgs::Datagram> incomingMsgs;
  Radio default_radio_configuration;
  Node node;
  size_t pose_reads=0, rf_attempts=0;
  std::function<std::tuple<bool,Pose,double>(const std::string&)> pose_update_f;
  std::function<std::tuple<bool,double,bool>(const Radio&,const State&,const State&,size_t)> communication_function;
  void SetPoseUpdateFunction(decltype(pose_update_f) f){
    pose_update_f=[this,f](const std::string&n){++pose_reads; return f(n);};
  }
  void SetCommunicationFunction(decltype(communication_function) f){
    communication_function=[this,f](const Radio&r,const State&a,const State&b,size_t bytes){
      ++rf_attempts;return f(r,a,b,bytes);
    };
  }
  void NotifyNeighbors(){} // Neighbor publication is outside this result's observable surface.
  void DispatchMessages();
  bool Bind(const std::string&,const std::string&);
  bool Register(const std::string&);
  bool Unregister(const std::string&);
  void Reset();
};
#include "broker.inc"

struct Time {int s=0; void Set(int t,int){s=t;} double Double(){return s;} };
struct CommsBrokerPlugin {
  Broker broker;
  Time simTime;
  std::map<std::string,Pose> poses;
  void UpdateIfNewBreadcrumbs(){}
  void OnPose(const ignition::msgs::Pose_V&);
  void setup(){
    broker.SetCommunicationFunction(&subt::communication_model::attempt_send);
#include "setup.inc"
  }
};
#include "pose.inc"

// Only an exact name-presence index. It is not a freshness or RF certificate.
// Hooks run at a declared serial common cut: after successful actual native
// table mutation or native sample ingestion (no queued command in that phase).
struct Presence {
  std::set<std::string> registered,seen,missing;
  size_t events=0, observations=0, first_inserts=0;
  void registration(const std::string&n,bool present){
    ++events;
    if(present) {registered.insert(n);if(!seen.count(n))missing.insert(n);}
    else {registered.erase(n);missing.erase(n);}
  }
  void batch(const ignition::msgs::Pose_V& m){
    for(const auto& p:m.v){
      ++observations;
      if(seen.insert(p.n).second){++first_inserts; missing.erase(p.n);}
    }
  }
  bool ready()const {return missing.empty();}
};
struct World {
  CommsBrokerPlugin p;
  Presence x;
  World() {p.setup();}
  void reg(const std::string &n) {
    assert(p.broker.Register(n));
    x.registration(n,p.broker.team->count(n));
  }
  void drop(const std::string &n) {
    const auto remaining=p.broker.team->count(n);
    assert(p.broker.Unregister(n)==bool(remaining));
    x.registration(n,p.broker.team->count(n));
  }
  void batch(int t,std::vector<ignition::msgs::Pose> v) {
    assert(p.broker.incomingMsgs.empty());
    const ignition::msgs::Pose_V m{{t},v};
    p.OnPose(m); x.batch(m);
  }
  struct Verdict{size_t reads; bool paid;};
  Verdict diagnostic(){
    auto& b=p.broker;
    assert(b.incomingMsgs.empty() && b.Bind("B","B:7"));
    const size_t reads=b.pose_reads,out=b.node.delivered.size(),packets=b.rf_attempts;
    b.incomingMsgs.push_back({"A","B","old diagnostic"});
    b.DispatchMessages();
    bool paid=b.node.delivered.size()==out+1;
    assert(b.rf_attempts==packets+size_t(paid));
    assert(b.incomingMsgs.size()==(paid?0:1)); // nothing popped for a missing ambient pose
    if(paid) assert(std::get<1>(b.node.delivered.back())=="old diagnostic");
    assert(paid==x.ready());
    b.Reset(); // between independent checks; native Reset is not recovery and drops queue + binds
    return {b.pose_reads-reads,paid};
  }
};
void replacement() {
  World w;
  w.reg("A"); w.reg("B");
  w.batch(10,{{"A",37},{"B",10}});
  assert(w.diagnostic().paid);
  auto old=w.p.broker.team->at("A");
  w.drop("A"); w.reg("A");
  auto fresh=w.p.broker.team->at("A");
  assert(old!=fresh);
  w.batch(20,{{"B",20}}); // no new A sample
  const auto v=w.diagnostic();
  assert(v.paid && v.reads==2);
  assert(fresh->rf_state.pose.x==37 && fresh->rf_state.update_stamp==20);
  assert(std::get<2>(w.p.broker.node.delivered.back())==17);
  w.reg("Z");
  assert(!w.diagnostic().paid);
  w.drop("Z");
  assert(w.diagnostic().paid);
  std::cout<<"Native registration replaces the radio object; the pose provider still returns the old name's value with the new batch stamp.\n";
}
struct Taken {
  std::shared_ptr<TeamMember> source; // identified at sample capture, not receipt
  unsigned capture; // declared source-local stable tick in this serial fixture
  double x;
};
bool qualifies(const Taken& sample,const std::shared_ptr<TeamMember>& current,
               unsigned earliest,double expected){
  return sample.source==current && earliest<=sample.capture && sample.x==expected;
}
void report_boundary() {
  using Export=std::tuple<double,double,size_t,bool>;
  std::vector<Export> unqualified;
  for(bool sampleFromReplacement : {false,true}){
    World w;
    w.reg("A");w.reg("B");w.batch(10,{{"A",37},{"B",10}});
    Taken sample{w.p.broker.team->at("A"),10,37};
    w.drop("A");w.reg("A");
    const auto current=w.p.broker.team->at("A");
    if(sampleFromReplacement){
      w.batch(20,{{"A",37},{"B",20}});
      sample={current,20,37};
    }else {
      w.batch(20,{{"B",20}});
    }
    const auto v=w.diagnostic();
    const auto& a=current->rf_state;
    unqualified.emplace_back(a.pose.x,a.update_stamp,v.reads,v.paid);
    assert(v.paid);
    assert(qualifies(sample,current,20,37)==sampleFromReplacement);
    // Copying the old value and labelling it with receive time doesn't
    // make the retired capture source eligible.
    if(!sampleFromReplacement){
      sample.capture=20;
      assert(!qualifies(sample,current,20,37));
    }
  }
  assert(unqualified[0]==unqualified[1]);
  std::cout<<"Equal native exports and independent deliveries can differ on fresh current-source evidence.\n";
}
void pending() {
  World w; auto& b=w.p.broker;
  w.reg("A");w.reg("B");w.reg("Z");
  w.batch(1,{{"A",37},{"B",10}});
  assert(b.Bind("B","B:7"));
  b.incomingMsgs.push_back({"A","B","old diagnostic"});
  b.DispatchMessages();
  assert(b.incomingMsgs.size()==1 && b.node.delivered.empty() && !w.x.ready());
  const ignition::msgs::Pose_V actualRefresh{{2},{{"Z",9}}};
  w.p.OnPose(actualRefresh); // native cache update then dispatch under serial replay
  w.x.batch(actualRefresh);
  assert(w.x.ready() && b.incomingMsgs.empty() && b.node.delivered.size()==1);
  assert(std::get<1>(b.node.delivered[0])=="old diagnostic");
  assert(b.rf_attempts==1);
}
void bounded_sweep(){
  size_t histories=0, positives=0, reads=0, mutations=0,samples=0, nFirst=0;
  for(unsigned key=0;key<4096;++key) {
    World w; w.reg("A");w.reg("B");w.batch(1,{{"A",0},{"B",1}});
    unsigned k=key;
    for(int j=0;j<4;++j,k/=8){
      int e=k%8;
      const std::string n=e%2?"Z2":"Z1";
      if(e<2)w.reg(n);
      else if(e<4)w.drop(n);
      else if(e<6)w.batch(j+2,{{n,double(j)}});
      else if(e==6)w.batch(j+2,{{"B",double(j)}});
      else w.batch(j+2,{}); // omissions are not deletions
      const auto v=w.diagnostic();
      positives+=v.paid; reads+=v.reads;
    }
    ++histories;mutations+=w.x.events; samples+=w.x.observations;nFirst+=w.x.first_inserts;
  }
  assert(histories==4096);
  std::cout<<histories<<" serial event sequences, "<<4*histories<<" native cuts, "<<positives
    <<" dispatched; "<<reads<<" native pose reads; "<<mutations<<" registration observations, "
    <<samples<<" ingested samples, "<<nFirst<<" first-name inserts in index account.\n";
}
int main(){
  std::ostringstream sink;
  auto* before=std::cerr.rdbuf(sink.rdbuf());
  replacement();
  pending();
  report_boundary();
  bounded_sweep();
  std::cerr.rdbuf(before);
  std::cout<<"One previously blocked diagnostic stayed queued until native pose ingress, then paid once. Presence index exactly matches native gate, with no RF or speedup claim.\n";
}
