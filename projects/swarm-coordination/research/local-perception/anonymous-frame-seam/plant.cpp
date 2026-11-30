#include "box2d/box2d.h"
#include <array>
#include <cassert>
#include <cmath>
#include <iostream>
#include <string>
using XY=std::array<int,2>;
XY transform(XY p,int k,int f){
  if(f)p[1]=-p[1];
  while(k--)p={-p[1],p[0]};
  return p;
}
struct Hit: b2RayCastCallback {
  bool hit=false;
  float ReportFixture(b2Fixture*,const b2Vec2&,const b2Vec2&,float fraction) override {
    hit=true;return fraction;
  }
};
int read_axis(int k,int f,int axis) {
  b2World w({0,0});b2BodyDef b;
  auto raw=transform(axis?XY{0,1}:XY{1,0},k,f);
  b.position={float(raw[0]),float(raw[1])};auto* marker=w.CreateBody(&b);
  b2CircleShape s;s.m_radius=.08f;marker->CreateFixture(&s,0);
  const std::array<XY,4> bearings = {XY{1,0},XY{0,1},XY{-1,0},XY{0,-1}};
  int result=-1;
  for(int i=0;i<4;i++){
    Hit cb;auto d=bearings[i];
    w.RayCast(&cb,{0,0},{1.125f*d[0],1.125f*d[1]});
    if(cb.hit){assert(result==-1);result=i;}
  }
  assert(result!=-1);
  return result;
}
int main(){
  int k,f;assert(std::cin>>k>>f && 0<=k && k<4 && 0<=f && f<2);
  int attempts=0; std::string c;
  while(std::cin>>c){
    if(c=="point"){
      int axis;assert(std::cin>>axis && 0<=axis && axis<=1);
      std::cout<<read_axis(k,f,axis)<<std::endl;
    }else if(c=="station"){
      int hand; assert(std::cin>>hand && (hand==0||hand==1));assert(++attempts==1);
      // One preassigned branch is consumed regardless of the interlock outcome.
      // Local collision guard is invoked only after the committed choice.
      b2World w({0,0}); b2BodyDef d;
      d.position={1, f==0 ? -1.f : 1.f};auto* block=w.CreateBody(&d);
      b2CircleShape s;s.m_radius=.3f;block->CreateFixture(&s,0);
      float side=hand==0?1.f:-1.f;
      Hit h; w.RayCast(&h,{0,side},{2,side});
      if(h.hit){std::cout<<"blocked"<<std::endl;continue;}
      d.type=b2_kinematicBody;d.position={0,side};auto* robot=w.CreateBody(&d);
      s.m_radius=.08f;robot->CreateFixture(&s,0);robot->SetLinearVelocity({1,0});
      w.Step(1,8,3);w.Step(1,8,3);
      assert(std::abs(robot->GetPosition().x-2)<1e-6);std::cout<<"complete"<<std::endl;
    }else if(c=="skip"){
      assert(++attempts==1);std::cout<<"owed"<<std::endl;
    }else return 2;
  }
}
