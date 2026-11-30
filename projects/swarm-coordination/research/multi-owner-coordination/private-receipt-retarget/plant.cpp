#include <box2d/box2d.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <string>

struct Local {
  int clock,rate,wait,target=-1,detected=-1,began=-1;
  bool opened=false;
  void sensor(bool indicates,int observer_cut){
    if(indicates && !opened) {
      opened=true;target=clock+wait;
      detected=observer_cut; // evaluation only, never consumed by command
    }
  }
  bool command()const {return opened && clock>=target;}
};
int main(int argc,char** argv){
 assert(argc==9);

 const int offset_a=std::stoi(argv[1]),offset_b=std::stoi(argv[2]);
 const int rate_a=std::stoi(argv[3]),rate_b=std::stoi(argv[4]);
 const int second=std::stoi(argv[5]),wait=std::stoi(argv[6]);
 const bool seen_b=std::stoi(argv[7])==1,allow=std::stoi(argv[8])==1;
 constexpr int hz=2048,end=4096;
 constexpr float dt=1.f/hz;
 std::array<Local,2> a{Local{offset_a,rate_a,wait},Local{offset_b,rate_b,wait}};
 b2World world({0,0});std::array<b2Body*,2> body{};
 b2BodyDef beacon;beacon.type=b2_kinematicBody;beacon.position={0,3};beacon.linearVelocity={1,0};
 auto marker=world.CreateBody(&beacon);
 for(int i=0;i<2;i++){
   b2BodyDef d;d.type=b2_dynamicBody;d.fixedRotation=true;d.allowSleep=false;
   d.position={1.5f*i,0};body[i]=world.CreateBody(&d);
   b2MassData m;m.mass=1;m.center={0,0};m.I=0;body[i]->SetMassData(&m);
   body[i]->ApplyLinearImpulseToCenter({.5f,0},true);
 }
 float lo=1.5f,hi=1.5f;
 const std::array<float,2> limits{1280*dt,second*dt};
 std::array<int,2> permit{}, retain{1,1};
 constexpr std::array<int,8> cuts{0,1408,1472,1536,1664,1728,1792,2049};
 for(int step=0;step<end;step++){
   if(std::find(cuts.begin(),cuts.end(),step)!=cuts.end()) {
     std::cout << step << ' ' << a[0].detected << ' ' << a[1].detected << std::endl;
     assert(bool(std::cin>>permit[0]>>permit[1]>>retain[0]>>retain[1]));
   }
   for(int i=0;i<2;i++){
     const bool readable=i==0 || seen_b;
     // Qualified local ideal sensor furnished by actual marker pose at
     // each lane's dedicated port, not a command from a common arbiter.
     const bool permitted=allow&&permit[i];
     a[i].sensor(allow&&readable&&(permitted||retain[i])&&marker->GetPosition().x>=limits[i],step);
     if(permitted&&a[i].command()&&body[i]->GetLinearVelocity().x>0) {
       if(a[i].began<0)a[i].began=step;
       body[i]->ApplyForceToCenter({-1,0},true);
     }
   }
   world.Step(dt,8,3);
   for(auto &p:a)p.clock+=p.rate;
   float g=body[1]->GetPosition().x-body[0]->GetPosition().x;
   lo=std::min(lo,g);hi=std::max(hi,g);
 }
 std::cout<<std::setprecision(12)<<a[0].detected<<' '<<a[1].detected<<' '
          <<a[0].began<<' '<<a[1].began<<' '<<lo<<' '<<hi<<' '
          <<body[0]->GetLinearVelocity().x<<' '<<body[1]->GetLinearVelocity().x<<"\n";
}
