#include <box2d/box2d.h>
#include <cassert>
#include <cmath>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <string>
int main(int argc,char** argv){
 assert(argc==2);
 const std::string leg(argv[1]);
 assert(leg=="recuperate"||leg=="dissipate");
 b2World world({0,0});
 b2BodyDef d;d.type=b2_dynamicBody;d.fixedRotation=true;d.allowSleep=false;
 auto b=world.CreateBody(&d);
 b2MassData ab;ab.mass=2;ab.center={0,0};ab.I=0;
 b->SetMassData(&ab);
 assert(b->GetMass()==2);
 b->ApplyLinearImpulseToCenter({2,0},true);
 const int n=256;
 const float h=1.f/4096;
 double removed=0;
 float impulse=0.f;
 for(int i=0;i<n;i++){
  const float u=b->GetLinearVelocity().x;
  b->ApplyForceToCenter({-32,0},true);world.Step(h,8,3);
  const float v=b->GetLinearVelocity().x;
  removed+=32*h*(double(u)+v)/2;impulse+=32*h;
 }
 const auto end=b->GetLinearVelocity().x;
 assert(end==0.f&&removed==1.&&impulse==2.f);
 const double imported=leg=="recuperate"?removed:0.;
 std::cout<<std::setprecision(12)<<end<<" "<<b->GetPosition().x<<" "
          <<removed<<" "<<imported<<" "<<impulse<<"\n";
}
