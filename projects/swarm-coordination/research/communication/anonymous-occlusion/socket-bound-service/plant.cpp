#include <box2d/box2d.h>
#include <array>
#include <cassert>
#include <cmath>
#include <iostream>
int main(int argc,char** argv){
    assert(argc==4);
    bool withdraw=argv[3][0]=='1';
    bool key_left=argv[2][0]=='1';
    bool swap=argv[1][0]=='1';
    constexpr int n=2048;
    constexpr float step=1.f/2048, r=.75f;
    constexpr double pi=3.141592653589793;
    b2World w({0,0});
    std::array<b2Body*,2> t{};
    for(int i=0;i<2;i++){
      b2BodyDef d;d.type=b2_kinematicBody;d.position={r*(1-2*i),0};
      t[i]=w.CreateBody(&d);
    }
    for(int j=1;j<=n;j++){
      double a=swap ? pi*j/n : 0.;
      for(int i=0;i<2;i++){
        const float k=r*(1-2*i);
        b2Vec2 dest{k*float(cos(a)),k*float(sin(a))};
        t[i]->SetLinearVelocity((1/step)*(dest-t[i]->GetPosition()));
      }
      w.Step(step,8,3);
      assert((t[0]->GetPosition()-t[1]->GetPosition()).Length()>=1.49f);
    }
    b2BodyDef marker;
    marker.type=b2_kinematicBody;marker.position={key_left ? -r : 0.0f,0};
    auto key=w.CreateBody(&marker);
    int body=-1;
    for(int i=0;i<2;i++){
       auto p=t[i]->GetPosition();
       assert(std::abs(std::abs(p.x)-r)<1.e-5f && std::abs(p.y)<1.e-5f);
       if(p.x<-.7 && std::abs(p.y)<.05){assert(body==-1);body=i;}
    }
    assert(body>=0);
    // Owner-private dock load test. The external optical listener gets
    // only two identical quantized positions, not body.
    bool loaded=(t[body]->GetPosition()-key->GetPosition()).Length()<.05f;
    for(auto p:t)p->SetLinearVelocity(b2Vec2_zero);
    if(withdraw)key->SetLinearVelocity({4,0});
    for(int j=0;j<64;j++)w.Step(step,8,3);
    bool final=(t[body]->GetPosition()-key->GetPosition()).Length()<.05f;
    std::cout<<body<<" "<<loaded<<" "<<final<<" left right\n";
}
