#include <box2d/box2d.h>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <string>

using V=std::array<float,2>;
constexpr int HZ=6144, T=8448, GAMMA=192, SAFE_PREFIX=3072;
constexpr float STEP=1.0f/HZ, LIMIT=5.0f/8;
struct Reading { V velocity; V position; };
class Physical {
  b2World world{{0,0}};
  std::array<b2Body*,2> lane;
  b2Body* incumbent;
  b2Body* create(float y) {
    b2BodyDef bd; bd.type=b2_dynamicBody;bd.fixedRotation=true;
    bd.allowSleep=false;bd.position={0,y};
    b2Body* b=world.CreateBody(&bd);
    b2MassData md;md.mass=1;md.center={0,0};md.I=0;
    b->SetMassData(&md); assert(b->GetMass()==1); return b;
  }
public:
  explicit Physical(int order) {
    lane={create(0),create(2)}; incumbent=create(4);
    for(int i=0;i<2;i++){
      lane[i]->ApplyLinearImpulseToCenter({i==order ? 1.f : 1.f/3,0},true);
      assert(lane[i]->GetPosition().x==0);
    }
  }
  Reading qualify(bool local,bool granted) const {
    assert(local&&granted); return audit();
  }
  Reading audit() const {
    return {{lane[0]->GetLinearVelocity().x,lane[1]->GetLinearVelocity().x},
            {lane[0]->GetPosition().x,lane[1]->GetPosition().x}};
  }
  float unrelated() const { return incumbent->GetLinearVelocity().x; }
  void apply(V f,bool reserved) {
    assert(f[0]>=0&&f[1]>=0&&f[0]+f[1]<=float(!reserved)+1e-6f);
    if(reserved)incumbent->ApplyForceToCenter({1,0},true);
    for(int i=0;i<2;i++)lane[i]->ApplyForceToCenter({-f[i],0},true);
    world.Step(STEP,8,3);
  }
};

V live_ratio(Reading m,float c){
  V f{0,0},r{1e20f,1e20f};
  for(int i=0;i<2;i++)if(m.velocity[i]>1e-7f)r[i]=(LIMIT-m.position[i])/m.velocity[i];
  int smallest=r[0]<=r[1]?0:1,other=1-smallest;
  if(m.velocity[smallest]<=1e-7f)return f;
  if(std::abs(r[other]-r[smallest])<.0005f){
    const float s=m.velocity[0]+m.velocity[1];
    for(int i=0;i<2;i++)f[i]=m.velocity[i]*std::min(c/s,1/STEP);
  }else{
    // No reverse impulse on the current physical reading. Spend remaining
    // legally available force on the other lane within this short step.
    f[smallest]=std::min(c,m.velocity[smallest]/STEP);
    f[other]=std::min(c-f[smallest],std::max(0.f,m.velocity[other])/STEP);
  }
  return f;
}
V direct(Reading m,float c,int first){
  V f{0,0};
  f[first]=std::min(c,std::max(0.f,m.velocity[first])/STEP);
  f[1-first]=std::min(c-f[first],std::max(0.f,m.velocity[1-first])/STEP);
  return f;
}

int main(int argc,char** argv){
  assert(argc==6);
  const int order=std::stoi(argv[1]), cut=std::stoi(argv[3]);
  const bool early_gap=std::string(argv[2])=="interleaved", grant=std::string(argv[4])=="held";
  const bool ref=std::string(argv[5])=="direct";
  assert(order==0||order==1); assert(cut>=0&&cut<SAFE_PREFIX);
  // Source fixture owns both the actuator calendar and the initial impulses.
  // The control branch never gets order/early_gap; it only sees c at this cut.
  const int begin=early_gap ? HZ:T-GAMMA;
  Physical p(order);
  const auto hidden=p.audit(); assert(hidden.position[0]==0&&hidden.position[1]==0);
  int direct_priority=-1, reads=0, failed=-1;
  V maxpos{0,0}; Reading at{};
  std::uint64_t prefix=1469598103934665603ULL;
  for(int t=0;t<T;t++){
    bool reserved=(begin<=t&&t<begin+GAMMA);
    float c=!reserved;V f{0,0};
    if(t==cut)at=p.audit(); // separate evaluator; not passed into an ineligible action
    if(t>=cut&&grant){
      const Reading m=p.qualify(true,grant);++reads;
      if(direct_priority<0)direct_priority=m.velocity[0]>=m.velocity[1]?0:1;
      f=ref?direct(m,c,direct_priority):live_ratio(m,c);
    }else if(t<SAFE_PREFIX) {
      f={c/2,c/2}; // no use of position, velocity or hidden high lane
      prefix^=f[0]>.1f?1:0; prefix*=1099511628211ULL;
    }
    const auto prior=p.audit();
    p.apply(f,reserved); const auto after=p.audit();
    for(int i=0;i<2;i++){
      assert(std::abs((prior.velocity[i]-after.velocity[i])-f[i]*STEP)<2e-7f);
      assert(after.velocity[i] > -1e-5f);
      maxpos[i]=std::max(maxpos[i],after.position[i]);
      if(maxpos[i]>LIMIT&&failed<0)failed=t+1;
    }
  }
  const auto end=p.audit();
  assert(std::abs(p.unrelated()-1.f/32)<1e-6f);
  std::cout<<std::setprecision(9)<<prefix<<" "<<reads<<" "<<failed<<" "
           <<at.position[0]<<" "<<at.position[1]<<" "<<at.velocity[0]<<" "<<at.velocity[1]<<" "
           <<maxpos[0]<<" "<<maxpos[1]<<" "<<end.velocity[0]<<" "<<end.velocity[1]<<" "
           <<p.unrelated()<<"\n";
}
