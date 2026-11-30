#include "box2d/box2d.h"
#include <algorithm>
#include <array>
#include <cmath>
#include <cassert>
#include <iomanip>
#include <iostream>
// Native translating footprints. The held scalar condition is an explicit
// resource interface, not a claim of physical cable tension calibration.
int main(){
  const float dt=1.f/1024;
  b2World world({0,0});
  std::array<b2Body*,2> v;
  for(int i=0;i<2;i++){
    b2BodyDef o;o.type=b2_kinematicBody;o.position={float(2*i),0};
    v[i]=world.CreateBody(&o);
    b2CircleShape s;s.m_radius=.99f;v[i]->CreateFixture(&s,0);
  }
  double t=0,a=0,b=2,lim=-100;
  char c;
  while(std::cin>>c){
    if(c=='l'){
      double proposed;std::cin>>proposed;
      if(a+b<proposed-1e-12){std::cout<<"refused"<<std::endl;continue;}
      lim=proposed;std::cout<<"held"<<std::endl;
    }else{
      assert(c=='p');double z,x,y;std::cin>>z>>x>>y;
      assert(z>t && std::abs(x-a)<=z-t+1e-12 && std::abs(y-b)<=z-t+1e-12);
      if(y-x<2-1e-12 || x+y<lim-1e-12){std::cout<<"refused"<<std::endl;continue;}
      int n=int(std::ceil((z-t)*256));
      for(int j=1;j<=n;j++){
        float A=float(a+(x-a)*j/n),B=float(b+(y-b)*j/n);
        v[0]->SetLinearVelocity({(A-v[0]->GetPosition().x)/dt,0});
        v[1]->SetLinearVelocity({(B-v[1]->GetPosition().x)/dt,0});
        world.Step(dt,8,3);
        float h=v[1]->GetPosition().x-v[0]->GetPosition().x;
        assert(h>1.985f);
        assert(std::abs(v[0]->GetPosition().x-A)<1e-5f && std::abs(v[1]->GetPosition().x-B)<1e-5f);
      }
      a=x;b=y;t=z;std::cout<<std::setprecision(12)<<t<<' '<<a<<' '<<b<<std::endl;
    }
  }
}
