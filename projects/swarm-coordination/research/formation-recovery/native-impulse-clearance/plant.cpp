#include <box2d/box2d.h>
#include <cassert>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <algorithm>

class Touch final : public b2ContactListener {
public:
 bool touched=false;
 void BeginContact(b2Contact *) override { touched=true; }
};
int main(int argc,char** argv) {
 assert(argc==4);
 bool grant=std::string(argv[3])=="held";
 float maxacc=std::stof(argv[2]); assert(maxacc==1.f || maxacc==3.2f);
 float impulse=std::stof(argv[1]);
 assert(impulse==1.f || impulse== -1.f);
 b2World world({0.f,0.f});
 Touch touch;world.SetContactListener(&touch);
 b2CircleShape shape;shape.m_radius=.5f;
 b2BodyDef bed;auto anchor=world.CreateBody(&bed);
 anchor->CreateFixture(&shape,0.f);
 b2BodyDef w;w.type=b2_dynamicBody;w.position={1.25f,0.f};
 w.fixedRotation=true; w.allowSleep=false;
 auto body=world.CreateBody(&w);
 auto f=body->CreateFixture(&shape,1.f);
 (void)f;
 // An external physical source changes momentum at the boundary.
 // It leaves the exact starting pose unchanged before stepping.
 body->ApplyLinearImpulseToCenter({impulse*body->GetMass(),0.f},true);
 assert(body->GetPosition().x==1.25f);
 auto report=[&](float lo,float hi) {
   std::cout<<std::setprecision(9)<<body->GetPosition().x<<" "
            <<body->GetLinearVelocity().x<<" "<<lo<<" "<<hi<<" "
            <<touch.touched<<std::endl;
 };
 report(1.25f,1.25f);
 const float dt=5.f/16.f;
 std::string cmd;
 while(std::cin>>cmd) {
   if(cmd=="revoke") { grant=false; std::cout<<"revoked"<<std::endl; continue; }
   if(cmd=="auto" && !grant) { std::cout<<"refused"<<std::endl; continue; }
   // The local authorized loop reads the actual body, not the sent bit.
   auto at=cmd.find('@');
   float duration=at==std::string::npos ? dt : std::stof(cmd.substr(at+1));
   assert(duration>0.f && duration<=dt);
   float h=duration/64;
   float accel=cmd=="auto" ? std::clamp(-body->GetLinearVelocity().x/dt,-maxacc,maxacc)
                           : std::stof(cmd);
   assert(std::fabs(accel)<=3.20001f);
   float lo=body->GetPosition().x,hi=lo;
   for(int k=0;k<64;k++) {
     body->ApplyForceToCenter({std::clamp(accel,-maxacc,maxacc)*body->GetMass(),0.f},true);
     world.Step(h,8,3);
     assert(std::fabs(body->GetPosition().y)<1e-5f);
     lo=std::min(lo,body->GetPosition().x);
     hi=std::max(hi,body->GetPosition().x);
   }
   report(lo,hi);
 }
 world.SetContactListener(nullptr);
}
