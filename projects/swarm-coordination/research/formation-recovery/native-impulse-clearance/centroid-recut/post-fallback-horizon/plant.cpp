#include <box2d/box2d.h>
#include <cassert>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <algorithm>
#include <string>
class Touch final : public b2ContactListener {
public:
 bool touched=false;
 void BeginContact(b2Contact *) override { touched=true; }
};
int main(int argc,char **argv){
 assert(argc==2);
 int sign=std::stoi(argv[1]);
 assert(std::abs(sign)==1);
 b2World world({0,0});b2CircleShape shape;shape.m_radius=.5f;
 Touch touch;world.SetContactListener(&touch);
 auto make=[&](float x,float mass,float speed) {
   b2BodyDef d;d.type=b2_dynamicBody;d.position={x,0};d.fixedRotation=true;d.allowSleep=false;
   auto b=world.CreateBody(&d); b->CreateFixture(&shape,1.f);
   b2MassData md;md.mass=mass;md.center.SetZero();md.I=0;b->SetMassData(&md);
   b->ApplyLinearImpulseToCenter({mass*speed,0},true);return b;
 };
 auto A=make(-.9375f,1,-.75f*sign), B=make(.3125f,3,.25f*sign);
 auto r=[&](){return B->GetPosition().x-A->GetPosition().x;};
 auto v=[&](){return B->GetLinearVelocity().x-A->GetLinearVelocity().x;};
 auto c=[&](){return (A->GetPosition().x+3*B->GetPosition().x)/4;};
 auto w=[&](){return (A->GetLinearVelocity().x+3*B->GetLinearVelocity().x)/4;};
 const float dt=5.f/16;
 auto report=[&](float lo,float hi,float mc){std::cout<<std::setprecision(9)<<r()<<" "<<v()<<" "<<c()<<" "<<w()<<" "<<lo<<" "<<hi<<" "<<mc<<" "<<touch.touched<<std::endl;};
 report(r(),r(),0);
 std::string mode, cmd;
 while(std::cin>>mode>>cmd){
   auto marker=cmd.find('@');
   float a=std::stof(cmd);
   float duration=marker==std::string::npos?dt:std::stof(cmd.substr(marker+1));
   assert(duration>0 && duration<=dt);
   float h=duration/64;
   float fA,fB;
   if(mode=="both")fA=-.75f*a,fB=.75f*a;
   else if(mode=="light")fA=-a,fB=0;
   else if(mode=="heavy")fA=0,fB=3*a;
   else assert(false);
   assert(std::fabs(fA)+std::fabs(fB)<=4.80001f);
   float lo=r(),hi=r(),mc=std::fabs(c());
   for(int i=0;i<64;i++){
     A->ApplyForceToCenter({fA,0},true);B->ApplyForceToCenter({fB,0},true);
     world.Step(h,8,3);
     lo=std::min(lo,r());hi=std::max(hi,r());mc=std::max(mc,std::fabs(c()));
   }
   report(lo,hi,mc);
 }
 world.SetContactListener(nullptr);
}
