int main() {
  // A scenario row is the completed graph/provenance cut plus the independent
  // backend capability for that active incarnation in this controlled fixture.
  // The real Physics branch, not the Python admission rule, emits the output.
  int i,feature;
  while(std::cin>>i>>feature){
    EntityComponentManager e;PhysicsChoice p;
    p.entityJointMap.supports=bool(feature);
    e.CreateComponent(1,components::JointVelocityCmd({5.}));
    p.apply(e);
    std::cout<<i;
    for(const auto& call:p.joint.calls)std::cout<<" "<<call;
    std::cout<<"\n";
  }
}
