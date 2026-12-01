#include "box2d/box2d.h"
#include <cassert>
#include <iomanip>
#include <iostream>
#include <cmath>
#include <string>

int main(int argc,char** argv){
  assert(argc==2);
  const std::string mode=argv[1];
  assert(mode=="fast"||mode=="reduced");
  const bool low=mode=="reduced";
  constexpr int N=1024, CUT=1920;
  constexpr float dt=1.f/N;
  b2World w({0,0});
  b2BodyDef a;
  a.type=b2_dynamicBody;a.fixedRotation=true;a.allowSleep=false;
  auto body=w.CreateBody(&a);
  b2CircleShape d;d.m_radius=.25f;
  body->CreateFixture(&d,1.f);
  b2MassData mass;mass.mass=1;mass.center={0,0};mass.I=0;
  body->SetMassData(&mass);
  int t=0;
  std::cout<<std::setprecision(12);
  auto output=[&](){
    assert(body->GetPosition().y==0&&body->GetLinearVelocity().y==0);
    std::cout<<t<<" "<<body->GetPosition().x<<" "<<body->GetLinearVelocity().x<<"\n";
  };
  auto step=[&](int count,int u){
    for(int i=0;i<count;i++){
      body->ApplyForceToCenter({float(u),0.f},true);
      w.Step(dt,12,8);t++;
      assert(body->GetLinearVelocity().x>=0&&body->GetLinearVelocity().x<=1);
      output();
    }
  };
  std::string first;
  assert(std::cin>>first&&first=="launch-compatible-prefix");
  output();
  step(387,0);step(128,8);step(1325,0);step(80,-8);
  assert(t==CUT);
  std::cout<<"cut "<<(low?4:8)<<std::endl;
  std::string request;
  assert(std::cin>>request);
  if(request=="go"){
    assert(!low);
    step(80,8);
    for(int i=0;i<8*N&&body->GetPosition().x<8;i++)step(1,0);
    assert(t==8693&&body->GetPosition().x>=8);
    step(128,-8);
    assert(body->GetLinearVelocity().x==0);
    step(128,0);
  }else{
    assert(request=="stop");
    step(low?96:48,low?-4:-8);
    assert(body->GetLinearVelocity().x==0);
    step(4096,0);
  }
}
