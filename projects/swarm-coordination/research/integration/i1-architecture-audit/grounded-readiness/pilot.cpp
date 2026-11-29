#define main upstream_main
#include "upstream_replay.cpp"
#undef main
namespace ignition::math {template<class T> using Pose3=::Pose;using Pose3d=::Pose;}
struct PoseSupplier {
  std::map<std::string,Pose> poses;
  struct SimTick {double Double() const {return now;}} simTime;
  void bind(Broker& b) {
#include "pose_lookup.inc"
    b.pose_update_f=updatePoseFunc;
  }
};
int main() {
  for (int arm: {0,1,2,3,4}) {
    World w(arm==4?1:2);
    using Grant=std::tuple<std::string,std::string,int>;
    const Grant current{"Q","publish-pose",2};
    const Grant retired{"Q","publish-pose",1};
    std::set<Grant> localJournal;
    int old=-1,received=-1,refused_attempt=-1;
    std::map<std::string,int> namedEffects;
    w.app.callbacks["Base:7"]=[&](auto from,auto dst,auto port,auto v){
      assert(from=="P");assert(dst=="Base"&&port==7);
      if(v=="D"){old=int(now*8);return;}
      assert(v=="G");assert(received<0);received=int(now*8);
      // Wire fixture maps exact G from P to this duty/version.
      localJournal.insert(current);
      if(received<=4)namedEffects.emplace("DUE_REMOTE_RECORD",received);
    };
    now=0;w.b.incomingMsgs.push_back({"P","Base","D"});w.b.DispatchMessages();
    assert(old==0&&w.b.incomingMsgs.empty());assert(w.state("P").bytes_sent.size()==1);
    PoseSupplier lookup;
    lookup.poses={{"P",{}},{"Base",{}}};
    lookup.bind(w.b);
    // Q is already registered; no removal right in these arms.
    for (int tick=1;tick<=9;++tick) {
      now=tick/8.;
      if(tick==1||(arm==4&&tick==9))w.b.incomingMsgs.push_back({"P","Base","G"});
      if(tick==2)namedEffects.emplace("UNRELATED_LOCAL_INSPECTION",tick);
      if(((arm==1||arm==4)&&tick==3)||(arm==2&&tick==6))localJournal.insert(current);
      if(arm==3&&tick==3)localJournal.insert(retired);
      // Current version authorizes the independent local publishing action.
      if(localJournal.count(current))lookup.poses.emplace("Q",Pose{});
      w.b.DispatchMessages();
      if(localJournal.count(current)==0) {
        assert(w.b.incomingMsgs.size()==1);
        assert(w.state("P").bytes_sent.size()==1);
        assert(received==-1);
      }
      if(arm==4&&tick==3) {
        assert(w.b.incomingMsgs.empty()&&received==-1);
        assert(w.state("P").bytes_sent.size()==1);
        refused_attempt=tick;
      }
    }
    assert(namedEffects.at("UNRELATED_LOCAL_INSPECTION")==2);
    int e[]={-1,3,6,-1,9};
    assert(received==e[arm]);
    assert(lookup.poses.count("Q")==size_t(arm==1||arm==2||arm==4));
    assert(namedEffects.count("DUE_REMOTE_RECORD")==size_t(arm==1));
    assert((refused_attempt>=0)==(arm==4));
    std::cout<<arm<<" callback "<<received<<" old "<<old<<" independent "
      <<namedEffects.at("UNRELATED_LOCAL_INSPECTION")<<" timely "
      <<namedEffects.count("DUE_REMOTE_RECORD")<<" budget refusal "<<refused_attempt<<"\n";
  }
}
