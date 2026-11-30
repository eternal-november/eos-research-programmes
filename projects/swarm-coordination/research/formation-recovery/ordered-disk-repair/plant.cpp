#include "box2d/box2d.h"
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <iostream>
#include <string>
int main() {
  // Safe ordered translating circular fixtures, in metres. Clearance and
  // fixed-site duty are separate admission predicates at the plant.
  constexpr float dt=1.f/1024;
  std::array<double,3> old{0,.36,.75}, next;
  std::array<b2Body*,3> body;
  b2World w({0,0});
  for (int i=0;i<3;i++) {
    b2BodyDef d;
    d.type=b2_kinematicBody; d.position={float(old[i]),0};
    body[i]=w.CreateBody(&d);
    b2CircleShape s; s.m_radius=.079f; body[i]->CreateFixture(&s,0);
  }
  int protect; double T,u;
  assert(std::cin>>protect>>T>>u>>next[0]>>next[1]>>next[2]);
  const double e=1e-8;
  auto safe=[&](const auto& v){
    return v[1]-v[0]>=.16-e && v[2]-v[1]>=.16-e &&
           v[1]-v[0]<=.42+e && v[2]-v[1]<=.42+e;
  };
  if (protect && std::abs(next[0])>e) { std::cout<<"old-duty-refusal\n";return 0; }
  if (!safe(next)||next[1]<u-e) {std::cout<<"guard-refusal\n";return 0;}
  for (int i=0;i<3;i++) if (std::abs(next[i]-old[i])>T+e) {
    std::cout<<"deadline-refusal\n";return 0;
  }
  for(int k=1;k<=256;k++){
    for(int i=0;i<3;i++){
      auto x=float(old[i]+(next[i]-old[i])*k/256);
      body[i]->SetLinearVelocity({(x-body[i]->GetPosition().x)/dt,0});
    }
    w.Step(dt,8,3);
    std::array<double,3> p;
    for(int i=0;i<3;i++) p[i]=body[i]->GetPosition().x;
    assert(p[1]-p[0]>.15999 && p[2]-p[1]>.15999);
    assert(p[1]-p[0]<.42001 && p[2]-p[1]<.42001);
    if(protect) assert(std::abs(p[0])<e);
  }
  bool connected = body[2]->GetPosition().x-body[0]->GetPosition().x<=.420001;
  std::cout<<(connected?"K3":"old-path-only") <<'\n';
}
