#include <box2d/box2d.h>
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <iomanip>
#include <iostream>
int main(int n,char**argv){
    assert(n==4);
    const int ready=std::atoi(argv[1]),expiry=std::atoi(argv[2]);
    const bool present=std::atoi(argv[3]);
    constexpr int H=256,r=64,end=1792,travel=576,dwell=32;
    const int start=std::max(ready,r),arrival=start+travel;
    b2World w({0,0});
    b2BodyDef sd,rd;sd.type=rd.type=b2_kinematicBody;
    sd.position={-.25f,ready/256.f};
    auto S=w.CreateBody(&sd),R=w.CreateBody(&rd);
    int leave=0,back=0,lost=-1,extra=0;
    double clearance=10;
    for(int i=0;i<=end;i++){
        const auto rr=R->GetPosition(),ss=S->GetPosition();
        if(i==32)std::cout<<"pickup "<<rr.x<<std::endl;
        if(i==start){
            std::cout<<"cut "<<rr.x<<" "<<ss.y<<std::endl;
            assert(bool(std::cin>>leave));
        }
        if(i==arrival&&leave)std::cout<<"target "<<rr.x<<std::endl;
        if(i==arrival+dwell&&leave){
            std::cout<<"ack "<<rr.x<<std::endl;
            assert(bool(std::cin>>back)&&(back==1||back==2));
            if(back==2)extra=32;
        }
        if(leave&&extra&&i==arrival+dwell+16)std::cout<<"poll "<<rr.x<<std::endl;
        if(leave&&extra&&i==arrival+dwell+32)std::cout<<"receipt "<<rr.x<<std::endl;
        bool leased=present&&i>=ready&&i<expiry&&std::abs(ss.y)<1e-6;
        if(rr.x>.250001&&!leased&&lost<0)lost=i;
        clearance=std::min(clearance,double((rr-ss).Length()));
        if(i==end)break;
        const int j=i+1;
        float want=std::min(j,r)/256.f;
        if(leave&&j>start){
            if(j<=arrival)want=(r+j-start)/256.f;
            else if(j<=arrival+dwell+extra)want=2.5;
            else want=std::max(r,640-(j-arrival-dwell-extra))/256.f;
        }
        float targetS=std::max(0,ready-j)/256.f;
        S->SetLinearVelocity({0,(targetS-ss.y)*H});
        R->SetLinearVelocity({(want-rr.x)*H,0});
        w.Step(1.f/H,8,3);
    }
    std::cout<<"finish "<<lost<<" "<<R->GetPosition().x<<" "<<std::setprecision(9)<<clearance<<"\n";
}
