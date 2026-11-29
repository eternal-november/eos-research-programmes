#include "life_prefix.inc"

// Use a second designated report robot, D, in a tiny civil diagnostic
// mission. Both are granted the same task but exactly one is still live.
// This fixture creates no real plant hold or lease.
void replay(int retired, int choice){
  constexpr Entity A=27,B=31,C=32,D=33;
  SimulationRunner w; auto& e=w.entityCompMgr; auto& data=*w.publisher.dataPtr;
  e.model(A,"A",37);e.model(B,"B",13);e.model(C,"C",4);e.model(D,"D",38);
  w.Step({19});
  assert(data.deletionPub.sent.empty());
  const Entity who=retired==0?A:D;
  e.RequestRemoveEntity(who,false);
  w.Step({20});
  const auto& raw=data.posePub.sent.back();
  assert(raw.h.secs==20 && raw.v.size()==4);
  assert((data.deletionPub.sent.back().ids==std::vector<uint32_t>{uint32_t(who)}));
  assert(e.HasEntity(A)==(retired==1) && e.HasEntity(D)==(retired==0));

  World radio;auto& broker=radio.p.broker;
  radio.reg("A");radio.reg("B");radio.reg("C");radio.reg("D");
  assert(broker.Bind("C","C:7"));
  broker.incomingMsgs.push_back({"B","C","diagnostic"});
  bool oldPaid=false;
  if(choice>=0){
    // This branch does not assume a stale cached pose authorizes the
    // earlier duty. An effect-side supply check is independent of plan.
    const auto id=choice==0?A:D;
    if(e.HasEntity(id)){
      broker.incomingMsgs.push_back({choice==0?"A":"D","C","old"});
      oldPaid=true;
    }
  }
  radio.p.OnPose(raw);
  assert(broker.incomingMsgs.empty() && broker.rf_attempts==1+unsigned(oldPaid));
  assert(broker.node.delivered.size()==1+unsigned(oldPaid));
  assert(std::get<1>(broker.node.delivered.front())=="diagnostic");
  if(oldPaid)assert(std::get<1>(broker.node.delivered.back())=="old");
  // Emit source-derived fields, captured retire marker, and observed
  // effect. The Python driver decides what view to give the observer.
  const auto noticeId=data.deletionPub.sent.back().ids.at(0);
  assert(noticeId==A||noticeId==D);
  std::cout<<retired<<" "<<choice<<" "<<(oldPaid?1:0)<<" "<<(noticeId==A?0:1)<<" ";
  for(const auto& p:raw.v)std::cout<<p.id<<":"<<p.n<<":"<<p.x<<";";
  std::cout<<"@"<<raw.h.secs<<"\n";
}
int main(){
  for(int w:{0,1})for(int move:{-1,0,1})replay(w,move);
}
