#include <box2d/box2d.h>
#include <cassert>
#include <iostream>
#include <string>
int main(int n,char**args){
    assert(n==2);
    const int phase=std::stoi(args[1]);
    assert(phase==0 || phase==1 || phase==2);
    b2World w({0,0});b2BodyDef d;d.type=b2_kinematicBody;
    d.position={(phase==0 ? -0.25f : (phase==1 ? 0.75f : 0.09375f)),0};
    d.linearVelocity={-1,0};
    auto b=w.CreateBody(&d);
    for(int t=0;t<=1024;t++){
        if(t==64||t==1024)
            std::cout<<t<<" "<<b->GetPosition().x<<" "<<(b->GetPosition().x>=0)<<"\n";
        w.Step(1.f/2048,8,3);
    }
}
