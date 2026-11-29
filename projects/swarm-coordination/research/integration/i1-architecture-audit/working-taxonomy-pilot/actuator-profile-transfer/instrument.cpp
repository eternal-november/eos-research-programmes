void table() {
  for(int f=0;f<4;++f) for(int r=0;r<3;++r) for(int v=0;v<3;++v)
    for(bool supported : {false,true}) {
      EntityComponentManager e;
      PhysicsChoice p;
      p.entityJointMap.supports=supported;
      if(f==1) e.force.emplace(std::vector<double>{});
      if(f>=2) e.force.emplace(std::vector{f==2?0.:4.});
      if(r==1) e.reset.emplace(std::vector<double>{});
      if(r==2) e.reset.emplace(std::vector{2.});
      if(v==1) e.velocity.emplace(std::vector<double>{});
      if(v==2) e.velocity.emplace(std::vector{5.});
      p.apply(e);
      std::cout<<"table "<<f<<" "<<r<<" "<<v<<" "<<supported;
      for(const auto& c:p.joint.calls)std::cout<<" "<<c;
      std::cout<<"\n";
  }
}
void handoff(const std::string& kind) {
  UpdateInfo t;
  EntityComponentManager e;
  ApplyJointForce writer;
  PhysicsChoice p;
  writer.data.OnCmdForce({4.});
  writer.PreUpdate(t,e);
  p.apply(e);
  assert(p.joint.calls==std::vector<std::string>{"force:4.000000"});
  p.clean(e);
  assert(e.force && e.force->Data()==std::vector{0.});
  if(kind!="retained")e.force.reset();
  if(kind=="unsupported")p.entityJointMap.supports=false;
  const bool preAbsent=!e.force && !e.reset;
  if(kind=="late")writer.PreUpdate(t,e); // authored single already queued old writer slice
  const bool useAbsent=!e.force && !e.reset;
  e.CreateComponent(1,components::JointVelocityCmd({5.}));
  p.apply(e);
  std::cout<<"handoff "<<kind<<" "<<preAbsent<<" "<<useAbsent<<" "<<p.entityJointMap.supports;
  for(const auto& c:p.joint.calls)std::cout<<" "<<c;
  std::cout<<"\n";
}
int main() {
  table();
  for(const auto *k : {"retained","removed","late","unsupported"})handoff(k);
}
