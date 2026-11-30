#include <box2d/box2d.h>
#include <algorithm>
#include <cassert>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <set>
int main(int argc,char** argv){
  assert(argc>=3);
  constexpr int N=4096;
  const double T=std::sqrt(2.),dt=T/N;
  const int deployment=std::stoi(argv[1]);
  std::set<int> events;
  for(int i=2;i<argc;i++)events.insert(std::stoi(argv[i]));
  b2World w({0,0});
  b2BodyDef x,y,r,z;x.type=y.type=r.type=z.type=b2_kinematicBody;
  x.position={-1,0};y.position={0,0};r.position={-1,0};z.position={.375f,3.f};
  auto F=w.CreateBody(&x),L=w.CreateBody(&y),R=w.CreateBody(&r),W=w.CreateBody(&z);
  int wall=-1,first_loss=-1;
  double clearance=10,reach=0,link=0;
  std::cout<<std::setprecision(12);
  for(int i=0;i<=N;i++){
    double a=-F->GetPosition().x,b=L->GetPosition().y;
    auto ray=a*b/(a+b);
    bool relay=deployment<=i&&std::abs(R->GetPosition().x)<1e-6;
    if(events.count(i)){
      std::cout<<i<<' '<<a<<' '<<b<<' '<<relay<<std::endl;
      int h;assert(bool(std::cin>>h));
      if(h){assert(wall<0); W->SetTransform({.3f,3.f},0);wall=i;}
    }
    bool direct=ray<=double(W->GetPosition().x);
    const double m=std::max(a,b);
    relay=relay&&std::hypot(m,.25)<=1.1;
    if(!direct&&!relay&&first_loss<0)first_loss=i;
    clearance=std::min(clearance,std::hypot(a,b));reach=std::max(reach,std::hypot(a,b));
    if(relay)link=std::max(link,std::hypot(m,.25));
    if(i==N)break;
    double k=T*(i+1)/N,xx,yy;
    if(k<=T/2){yy=k;xx=std::sqrt(1-yy*yy);}
    else{xx=T-k;yy=std::sqrt(1-xx*xx);}
    F->SetLinearVelocity((1.f/float(dt))*(b2Vec2(-xx,0)-F->GetPosition()));
    L->SetLinearVelocity((1.f/float(dt))*(b2Vec2(0,yy)-L->GetPosition()));
    if(deployment<=N){
      auto goal=float(-1.+std::min(1.,double(i+1)/deployment));
      R->SetLinearVelocity({(goal-R->GetPosition().x)/float(dt),0});
    }
    w.Step(float(dt),8,3);
  }
  std::cout<<wall<<' '<<first_loss<<' '<<clearance<<' '<<reach<<' '<<link<<"\n";
}
