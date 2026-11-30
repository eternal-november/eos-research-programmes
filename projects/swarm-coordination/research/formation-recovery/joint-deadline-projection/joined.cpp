#include "box2d/box2d.h"
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <iomanip>
#include <iostream>
int main(){
  constexpr float dt=1.f/1024.f;
  std::array<double,3> x{0,.38,.76};
  std::array<b2Body*,3> body;
  b2World world({0,0});
  for(auto i=0;i<3;i++){
    b2BodyDef d;d.type=b2_kinematicBody;d.position={float(x[i]),0};
    body[i]=world.CreateBody(&d);b2CircleShape s;s.m_radius=.079f;body[i]->CreateFixture(&s,0);
  }
  double t=0,T;
  std::array<double,3> goal;int command;
  while(std::cin>>command>>T>>goal[0]>>goal[1]>>goal[2]){
    const double e=1e-8;
    bool old=goal[1]-goal[0]>=.16-e && goal[2]-goal[1]>=.16-e &&
             goal[1]-goal[0]<=.42+e && goal[2]-goal[1]<=.42+e;
    bool first=!(command&1)||goal[1]-goal[0]<=.24+e;
    bool second=!(command&2)||goal[2]-goal[1]<=.23+e;
    bool speed=T>t;
    for(int i=0;i<3;i++)speed &= std::abs(goal[i]-x[i])<=T-t+e;
    if(!old||!first||!second||!speed){std::cout<<"refused"<<std::endl;continue;}
    for(int k=1;k<=128;k++){
      std::array<double,3> p;
      for(int i=0;i<3;i++){
        const float y=float(x[i]+(goal[i]-x[i])*k/128);
        body[i]->SetLinearVelocity({(y-body[i]->GetPosition().x)/dt,0});
      }
      world.Step(dt,8,3);
      for(int i=0;i<3;i++)p[i]=body[i]->GetPosition().x;
      for(int i=0;i<2;i++)assert(p[i+1]-p[i]>.15999 && p[i+1]-p[i]<.42001);
    }
    for(int i=0;i<3;i++)assert(std::abs(goal[i]-body[i]->GetPosition().x)<1e-6);
    x=goal;t=T;std::cout<<"accepted"<<std::endl;
  }
}
