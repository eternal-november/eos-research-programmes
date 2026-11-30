#include "box2d/box2d.h"
#include <cassert>
#include <iostream>
#include <cmath>

int main(){
  b2World w({0,0});
  const float dt=1.f/1024;
  b2BodyDef g;g.type=b2_kinematicBody;g.position={1.5f,0};
  auto gate=w.CreateBody(&g);
  b2PolygonShape plate;plate.SetAsBox(.1f,.4f);
  gate->CreateFixture(&plate,0);
  b2BodyDef v;v.type=b2_dynamicBody;v.bullet=true;v.fixedRotation=true;
  v.position={0,0};
  auto carrier=w.CreateBody(&v);
  v.position={0,3};
  auto old=w.CreateBody(&v);
  b2CircleShape disc;disc.m_radius=.14f;
  carrier->CreateFixture(&disc,1);
  old->CreateFixture(&disc,1);
  auto steps=[&](int n){for(int k=0;k<n;k++)w.Step(dt,12,8);};
  char a;bool finished=false,opened=false;
  while(std::cin>>a){
    if(a=='o'){
      old->SetLinearVelocity({48,0});steps(64);old->SetLinearVelocity({0,0});
      assert(old->GetPosition().x>2.5f);std::cout<<"old"<<std::endl;
    }else if(a=='p'){
      assert(!opened&&!finished);
      gate->SetLinearVelocity({0,32});steps(32);gate->SetLinearVelocity({0,0});
      assert(gate->GetPosition().y>.99f);
      opened=true;std::cout<<"prepared"<<std::endl;
    }else if(a=='c'||a=='d'){
      assert(!finished);
      carrier->SetLinearVelocity({48,0});steps(64);carrier->SetLinearVelocity({0,0});
      finished=carrier->GetPosition().x>2.5f;
      if(finished)std::cout<<a<<std::endl;
      else std::cout<<"blocked"<<std::endl;
    }else assert(false);
  }
}
