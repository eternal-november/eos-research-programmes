#include <box2d/box2d.h>
#include <cassert>
#include <cmath>
#include <algorithm>
#include <array>
#include <iostream>
#include <iomanip>
#include <string>
int main(int argc,char** argv) {
 assert(argc==3||argc==4);
 const int skew=argc==4?std::stoi(argv[3]):0;
 assert(-512<=skew&&skew<=512);
 const bool left=std::string(argv[1])=="brake";
 const bool right=std::string(argv[2])=="brake";
 b2World world({0,0});
 std::array<b2Body*,2> body{};
 for (int i=0;i<2;i++){
   b2BodyDef d;d.type=b2_dynamicBody;d.fixedRotation=true;d.allowSleep=false;
   d.position={float(i)*1.5f,0};
   body[i]=world.CreateBody(&d);
   b2MassData mass;mass.mass=1;mass.center={0,0};mass.I=0;
   body[i]->SetMassData(&mass);
   body[i]->ApplyLinearImpulseToCenter({.5f,0},true);
 }
 constexpr float dt=1.f/2048;
 float lo=1.5f,hi=1.5f;
 const std::array<int,2> start{1536-std::max(0,skew),1536+std::min(0,skew)};
 const std::array<bool,2> active{left,right};
 for(int k=0;k<2560;k++){
   for(int j=0;j<2;j++)
     if(active[j]&&start[j]<=k&&k<start[j]+1024)body[j]->ApplyForceToCenter({-1,0},true);
   world.Step(dt,8,3);
   float d=body[1]->GetPosition().x-body[0]->GetPosition().x;
   lo=std::min(lo,d);hi=std::max(hi,d);
 }
 std::cout<<std::setprecision(12)<<lo<<" "<<hi<<" "
          <<body[0]->GetLinearVelocity().x<<" "<<body[1]->GetLinearVelocity().x<<"\n";
}
