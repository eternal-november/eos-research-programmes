#include <box2d/box2d.h>
#include <array>
#include <cassert>
#include <cmath>
#include <iostream>
#include <string>
int main(int argc,char** argv){
  assert(argc==4);
  const bool initialSwap=argv[1][0]=='1', requestSwap=argv[2][0]=='1', mimic=argv[3][0]=='1';
  constexpr int n=2048; constexpr float dt=1.f/n,r=.75f;
  constexpr double pi=3.141592653589793;
  b2World w({0,0});
  std::array<b2Body*,2> frame{},load{};
  for(int i=0;i<2;++i){
    b2BodyDef d;d.type=b2_kinematicBody;d.position={r*(1-2*i)*(initialSwap?-1:1),0};
    frame[i]=w.CreateBody(&d);
    b2BodyDef l;l.type=b2_dynamicBody;l.position={0,float(4+2*i)};
    l.fixedRotation=true;l.allowSleep=false;
    load[i]=w.CreateBody(&l);
    b2MassData mass;mass.mass=1;mass.center={0,0};mass.I=0;
    load[i]->SetMassData(&mass);
  }
  auto occupant=[&]()->int{
    int i=-1;
    for(int j=0;j<2;j++){
      const auto p=frame[j]->GetPosition();
      if(p.x<-.7f&&std::abs(p.y)<.05f){assert(i==-1);i=j;}
    }
    assert(i!=-1);
    return i;
  };
  auto amount=[&](int i){return int(std::round(load[i]->GetLinearVelocity().x*4));};
  // Continuity is imposed only if the scoped local owner actually installs
  // its hold. No assumption that an arbitrary external force obeys.
  int hold=0;assert(bool(std::cin>>hold));
  int first=occupant();
  load[first]->ApplyLinearImpulseToCenter({.25f,0},true);
  assert(amount(first)==1);
  std::cout<<"first-impulse 1"<<std::endl;
  const bool move=requestSwap&&!hold;
  for(int t=1;t<=n;t++){
    const double a=move?pi*t/n:0.;
    for(int j=0;j<2;j++){
      float d=r*(1-2*j)*(initialSwap?-1:1);
      b2Vec2 target{d*float(cos(a)),d*float(sin(a))};
      frame[j]->SetLinearVelocity((1/dt)*(target-frame[j]->GetPosition()));
      assert(frame[j]->GetLinearVelocity().Length()<2.4f);
    }
    w.Step(dt,8,3);
    assert((frame[0]->GetPosition()-frame[1]->GetPosition()).Length()>=1.49f);
  }
  int last=occupant();
  if(mimic&&move)load[last]->ApplyLinearImpulseToCenter({.25f,0},true);
  std::cout<<"left right "<<amount(last)<<std::endl;
  int permit=0;assert(bool(std::cin>>permit));
  if(permit==2){
    // Only the authorized one-direction fixed-radius return rail is available.
    std::array<b2Vec2,2> start{frame[0]->GetPosition(),frame[1]->GetPosition()};
    double maxspeed=0;
    for(int t=1;t<=n;t++) {
      double a=pi*t/n;
      for(int i=0;i<2;i++){
        auto q=start[i];
        b2Vec2 target{float(q.x*cos(a)-q.y*sin(a)),float(q.x*sin(a)+q.y*cos(a))};
        frame[i]->SetLinearVelocity((1/dt)*(target-frame[i]->GetPosition()));
        maxspeed=std::max(maxspeed,double(frame[i]->GetLinearVelocity().Length()));
      }
      w.Step(dt,8,3);
      assert((frame[0]->GetPosition()-frame[1]->GetPosition()).Length()>=1.49f);
    }
    assert(maxspeed<2.4&&maxspeed>2.35);
    last=occupant();
  }
  if(permit)load[last]->ApplyLinearImpulseToCenter({.25f,0},true);
  std::cout<<first<<" "<<last<<" "<<amount(0)<<" "<<amount(1)<<" "<<(permit&&first==last)<<"\n";
}
