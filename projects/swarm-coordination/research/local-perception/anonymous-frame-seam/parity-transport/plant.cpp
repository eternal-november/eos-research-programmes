#include "box2d/box2d.h"
#include <array>
#include <cassert>
#include <cmath>
#include <iostream>
#include <string>
class Hit: public b2RayCastCallback {
public:
  bool hit=false;
  float ReportFixture(b2Fixture*,const b2Vec2&,const b2Vec2&,float f) override {hit=true;return f;}
};
static std::array<int,2> turn(std::array<int,2> v,int k) {
  for(int i=0;i<k;i++)v={-v[1],v[0]};
  return v;
}
int main(){
  b2World w({0,0});
  int a,f;assert(std::cin>>a>>f && a>=0&&a<4&&f>=0&&f<2);
  b2CircleShape disk;disk.m_radius=.075f;
  b2BodyDef D;
  auto* X=w.CreateBody(&D);X->CreateFixture(&disk,0);
  auto* Y=w.CreateBody(&D);Y->CreateFixture(&disk,0);
  b2CircleShape guard;guard.m_radius=.30f;
  auto* block=w.CreateBody(&D);block->CreateFixture(&guard,0);
  auto* socket=w.CreateBody(&D);socket->CreateFixture(&guard,0);socket->SetTransform({9,9},0);
  auto pose=[&]{
    auto x=turn({1,0},a),y=turn({0,f?-1:1},a);
    X->SetTransform({float(x[0]),float(x[1])},0);
    Y->SetTransform({float(y[0]),float(y[1])},0);
    block->SetTransform({4,f?1.f:-1.f},0);
    w.Step(.001f,4,2);
  };
  auto bearing=[&](b2Body* B){
    int found=-1;
    assert(B==X||B==Y);
    // Tagged ports in isolated channels; no absolute position query.
    auto* other=B==X?Y:X;
    other->SetEnabled(false);
    for(int k=0;k<4;k++) {
      const auto v=turn({1,0},k);Hit h;
      w.RayCast(&h,{0,0},{1.125f*v[0],1.125f*v[1]});
      if(h.hit){assert(found<0);found=k;}
    }
    other->SetEnabled(true);
    assert(found>=0);return found;
  };
  pose();
  std::string c; bool held=false,spent=false;int attempts=0,stage=0;
  while(std::cin>>c){
    if(c=="capture"){
      assert(stage==0);
      std::cout<<bearing(X)<<' '<<bearing(Y)<<std::endl;
    } else if(c=="edit" || c=="late"){
      assert(c=="edit" ? stage<2 : stage==2);
      int k,s;assert(std::cin>>k>>s && k>=0&&k<4&&s>=0&&s<2);
      a=(a+(f?4-k:k))%4;f^=s;pose();++stage;
      std::cout<<"applied"<<std::endl;
    } else if(c=="held"){
      assert(stage==2 || stage==3);
      int keep;assert(std::cin>>keep && keep>=0&&keep<2);
      held=keep;socket->SetTransform(held?b2Vec2{2,0}:b2Vec2{9,9},0);
      std::cout<<"held "<<int(held)<<std::endl;
    } else if(c=="probe"){
      assert(stage>=2 && attempts==0 && !spent);
      spent=true;
      b2CircleShape pin;pin.m_radius=.025f;
      bool occupied=b2TestOverlap(&pin,0,&guard,0,b2Transform({2,0},b2Rot(0)),socket->GetTransform());
      assert(occupied==held);
      if(occupied){std::cout<<"reserved"<<std::endl;continue;}
      // A collar co-mounted to the X-axis locates two candidate pads for a
      // contact feeler. This primitive does not use the cardinal ray reader.
      const auto x=X->GetPosition();
      auto touched=[&](float h){
        return b2TestOverlap(&pin,0,&disk,0,b2Transform({-h*x.y,h*x.x},b2Rot(0)),Y->GetTransform());
      };
      bool left=touched(1),right=touched(-1);assert(left!=right);
      std::cout<<int(right)<<std::endl;
    }else if(c=="inspect"){
      assert(stage>=2 && ++attempts==1);
      int j;assert(std::cin>>j && j>=0&&j<2);float side=j?-1:1;
      Hit h;w.RayCast(&h,{3,side},{5,side});
      if(h.hit){std::cout<<"blocked"<<std::endl;continue;}
      D.type=b2_kinematicBody;D.position={3,side};
      auto* cart=w.CreateBody(&D);cart->CreateFixture(&disk,0);
      cart->SetLinearVelocity({1,0});
      w.Step(1,8,3);w.Step(1,8,3);
      assert(std::abs(cart->GetPosition().x-5)<1e-6);
      std::cout<<"complete"<<std::endl;
    }else if(c=="side"){
      // Work at the separate station is physically kept in (3,4).
      D.type=b2_kinematicBody;D.position={3,4};
      auto* side=w.CreateBody(&D);side->CreateFixture(&disk,0);
      side->SetLinearVelocity({1,0});w.Step(1,8,3);
      assert(std::abs(side->GetPosition().x-4)<1e-6);
      std::cout<<"sampled"<<std::endl;
    } else return 2;
  }
}
