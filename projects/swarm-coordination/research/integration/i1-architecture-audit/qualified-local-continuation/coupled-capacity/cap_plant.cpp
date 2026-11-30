#include "box2d/box2d.h"
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <iomanip>
#include <iostream>

// Models two annular guides with an ideal constrained cable. The taut cable
// law is analytic; Box2D executes the two moving footprint centers.
int main(int argc,char** argv){
  assert(argc==3);
  const bool plus=std::string(argv[1])=="plus";
  double limit=std::stod(argv[2]);
  const double pi=std::acos(-1.),r=6/pi;
  const float dt=1.f/4096;
  b2World w({0,0});
  auto point=[&](double x){return b2Vec2(float(r*std::cos(x/r)),float(r*std::sin(x/r)));};
  std::array<b2Body*,2> actors;
  for(int i=0;i<2;i++){
    b2BodyDef def;def.type=b2_kinematicBody;def.position=point(i*6);
    actors[i]=w.CreateBody(&def);b2CircleShape c;c.m_radius=.14f;actors[i]->CreateFixture(&c,0);
  }
  double t=0,a=0,b=6,tt,aa,bb,mn=10,mx=0;
  char action;
  while(std::cin>>action){
    if(action=='l'){ double new_limit; std::cin>>new_limit;
      const double actual=plus?b-a:12-b+a;
      if(actual>new_limit+1e-10)std::cout<<"blocked"<<std::endl;
      else{limit=new_limit;mx=actual;std::cout<<"applied"<<std::endl;}
      continue;
    }
    assert(action=='p'); std::cin>>tt>>aa>>bb;
    double delta=tt-t;assert(delta>0);
    assert(std::abs(aa-a)<=delta+1e-10 && std::abs(bb-b)<=delta+1e-10);
    int n=int(std::ceil(delta*1024));
    for(int j=0;j<=n;j++){
      const double x=a+(aa-a)*j/n,y=b+(bb-b)*j/n,gap=y-x;
      const double cable=plus?gap:12-gap;
      assert(gap>=2-1e-10&&gap<=10+1e-10&&cable<=limit+1e-10);
      mx=std::max(mx,cable);
      std::array<b2Vec2,2> p{point(x),point(y)};
      for(int i=0;i<2;i++)actors[i]->SetLinearVelocity((1.f/dt)*(p[i]-actors[i]->GetPosition()));
      w.Step(dt,8,3);
      for(int i=0;i<2;i++)assert((actors[i]->GetPosition()-p[i]).Length()<1e-5f);
      const auto sep=(actors[0]->GetPosition()-actors[1]->GetPosition()).Length();
      assert(sep>.28f+.001f);
      mn=std::min(mn,double(sep));
    }
    a=aa;b=bb;t=tt;
    for(int i=0;i<2;i++)actors[i]->SetLinearVelocity({0,0});
    std::cout<<std::setprecision(14)<<t<<' '<<a<<' '<<b<<' '<<mn<<' '<<mx<<' '<<(plus?b-a:12-b+a)<<std::endl;
  }
}
