#include <box2d/box2d.h>
#include <algorithm>
#include <cassert>
#include <cmath>
#include <iomanip>
#include <iostream>
int main(int n,char**argv){
  assert(n==3);bool adaptive=argv[1][0]=='1';int cut=std::stoi(argv[2]);
  constexpr int N=4096;
  const double T=std::sqrt(2.),dt=T/N;
  b2World w({0,0});
  b2BodyDef x,y;x.type=y.type=b2_kinematicBody;x.position={-1,0};y.position={0,0};
  auto F=w.CreateBody(&x),L=w.CreateBody(&y);
  double clearance=10,reach=0,rayfull=0,raysuffix=0,maxspeed=0;
  double configured=.375;
  std::cout<<std::setprecision(12);
  for(int i=0;i<=N;i++){
    double a=-F->GetPosition().x,b=L->GetPosition().y;
    double dist=std::hypot(a,b),ray=a*b/(a+b);
    clearance=std::min(clearance,dist);reach=std::max(reach,dist);rayfull=std::max(rayfull,ray);
    if(i>=cut)raysuffix=std::max(raysuffix,ray);
    double h=i>=cut?.3:configured;
    if(i==N/8||i==N/2||i==7*N/8)std::cout<<i<<' '<<a<<' '<<b<<' '<<ray<<' '<<(ray<=h)<<"\n";
    if(i==N)break;
    double k=T*(i+1)/N,xx,yy;
    if(adaptive){
      if(k<=T/2){yy=k;xx=std::sqrt(1-yy*yy);}
      else{xx=T-k;yy=std::sqrt(1-xx*xx);}
    }else{yy=1.0*(i+1)/N;xx=1-yy;}
    auto vf=(1.f/float(dt))*(b2Vec2(-xx,0)-F->GetPosition());
    auto vl=(1.f/float(dt))*(b2Vec2(0,yy)-L->GetPosition());
    maxspeed=std::max({maxspeed,double(vf.Length()),double(vl.Length())});
    F->SetLinearVelocity(vf);L->SetLinearVelocity(vl);w.Step(float(dt),8,3);
  }
  std::cout<<clearance<<' '<<reach<<' '<<rayfull<<' '<<raysuffix<<' '<<maxspeed<<"\n";
}
