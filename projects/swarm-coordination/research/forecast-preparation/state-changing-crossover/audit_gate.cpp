#include "box2d/box2d.h"
#include <array>
#include <cassert>
#include <cmath>
#include <iostream>
#include <string>

// A test drive displaces two coupled stops even when it fails to cross.
// Hidden first-use obstruction is conveyed by contact/motion, not a bit read.
int main(int argc,char** argv){
  assert(argc==5);
  b2World w({0,0});
  std::array<b2Body*,2> gate,body;
  std::array<int,2> old{std::stoi(argv[1]),std::stoi(argv[2])};
  std::array<int,2> newv{std::stoi(argv[3]),std::stoi(argv[4])};
  const float dt=1.f/1024;
  auto move=[&](std::array<int,2> law){
    for(int i=0;i<2;i++) {
      const float dest=3*i+(law[i]?0:1);
      gate[i]->SetLinearVelocity({0,(dest-gate[i]->GetPosition().y)/(dt*32)});
    }
    for(int j=0;j<32;j++)w.Step(dt,12,8);
    for(auto* a:gate)a->SetLinearVelocity({0,0});
  };
  for(int i=0;i<2;i++){
    b2BodyDef q;q.type=b2_kinematicBody;q.position={1.5f,3.f*i+(old[i]?0.f:1.f)};
    gate[i]=w.CreateBody(&q);b2PolygonShape s;s.SetAsBox(.1f,.3f);gate[i]->CreateFixture(&s,0);
    b2BodyDef d;d.type=b2_dynamicBody;d.position={0,3.f*i};d.bullet=true;d.fixedRotation=true;
    body[i]=w.CreateBody(&d);b2CircleShape c;c.m_radius=.15f;body[i]->CreateFixture(&c,1);
  }
  char action;int done=0,last=-1;
  while(std::cin>>action){
    if(action=='p'){
      int i;std::cin>>i;assert(0<=i&&i<2&&i!=last);
      body[i]->SetLinearVelocity({48,0});
      for(int k=0;k<64;k++)w.Step(dt,12,8);
      bool missed=body[i]->GetPosition().x<2.5f;
      body[i]->SetLinearVelocity({0,0});
      done++;last=i;
      if(done==1){
        // Explicit, declared mechanical carryover. Move actual rigid shapes.
        move({0,0});
      }
      std::cout << missed<<std::endl;
    } else if(action=='t') {
      assert(done==1&&last>=0);
      auto* b=body[last];
      b->SetLinearVelocity({(0-b->GetPosition().x)/(dt*64),0});
      for(int k=0;k<64;k++)w.Step(dt,12,8);
      b->SetLinearVelocity({0,0});
      assert(std::fabs(b->GetPosition().x)<.00002f);
      last=-1;
      std::cout << "home"<<std::endl;
    } else if(action=='r'||action=='s') {
      assert(done>=1);
      move(action=='r'?old:newv);
      std::cout << "reset"<<std::endl;
    } else assert(false);
  }
}
