#include <box2d/box2d.h>
#include <algorithm>
#include <cassert>
#include <cmath>
#include <iomanip>
#include <iostream>
int main(int argc,char**argv){
    assert(argc==4);
    const int expiry=std::stoi(argv[1]);
    bool offdock=argv[2][0]=='1', breakhold=argv[3][0]=='1';
    constexpr int Hz=256;constexpr float dt=1.f/Hz;
    b2World world({0,0});
    b2BodyDef lead,tail;lead.type=tail.type=b2_kinematicBody;
    tail.position={4,0};
    auto A=world.CreateBody(&lead),B=world.CreateBody(&tail);
    int prepare, delay=100;
    assert(bool(std::cin>>prepare));
    auto outward=[](double t){
        t=std::clamp(t,0.,5.);
        if(t<=1)return b2Vec2(0,t);
        return b2Vec2(t-1,1);
    };
    auto back=[](double t){
        t=std::clamp(t,0.,6.);
        if(t<=1)return b2Vec2(4,-t);
        if(t<=5)return b2Vec2(5-t,-1);
        return b2Vec2(0,t-6);
    };
    int lossL=-1,lossR=-1;
    float closest=100;
    for(int i=0;i<=15*Hz;i++){
        const double t=i*dt;
        auto a=A->GetPosition(),b=B->GetPosition();
        if(i==5*Hz){
            // Source sees actual kinematic arrival on the off-dock pad.
            bool pad=(a-b2Vec2(4,1)).Length()<.001f;
            std::cout<<"pad "<<pad<<std::endl;
            assert(bool(std::cin>>delay));
        }
        if(i==6*Hz&&delay==99){
            bool pad=(a-b2Vec2(4,1)).Length()<.001f;
            std::cout<<"later "<<pad<<std::endl;
            assert(bool(std::cin>>delay));
            assert(delay==1||delay==-2);
        }
        const double begin=5+std::max(0,delay);
        bool borrowed=prepare&&t<=expiry;
        bool qualified=offdock&&delay>=0&&delay<99&&t>=begin&&
            (a.x>3.999 && a.y>=-.001 && a.y<=1.001) && (!breakhold||t<begin+.5);
        if(!borrowed&&a.Length()>.001f&&b.Length()>.001f&&lossL<0)lossL=i;
        if(!qualified&&(a-b2Vec2(4,0)).Length()>.001f&&(b-b2Vec2(4,0)).Length()>.001f&&lossR<0)lossR=i;
        closest=std::min(closest,(a-b).Length());
        if(i==15*Hz)break;
        const double u=t+dt;
        b2Vec2 targetA(0,0),targetB(4,0);
        if(prepare){
            if(u<=5)targetA=outward(u);
            else if(delay==99)targetA={4,1};
            else if(delay<0)targetA=outward(9-delay-u);
            else if(u<=begin+1)targetA={4,1};
            else targetA={4,float(std::max(0.,begin+2-u))};
            if(delay>=0&&delay<99)targetB=back(u-begin);
        }
        A->SetLinearVelocity((1.f/dt)*(targetA-a));B->SetLinearVelocity((1.f/dt)*(targetB-b));
        world.Step(dt,8,3);
    }
    bool complete=(A->GetPosition()-b2Vec2(4,0)).Length()<.001&&B->GetPosition().Length()<.001;
    bool restored=A->GetPosition().Length()<.001&&(B->GetPosition()-b2Vec2(4,0)).Length()<.001;
    std::cout<<lossL<<" "<<lossR<<" "<<std::setprecision(8)<<closest<<" "<<complete<<" "<<restored<<"\n";
}
