// Offline exact rational rail: units 1/16, linear interpolation between
// accepted knots. A physical-limit candidate is checked before dispatch.
#include <cassert>
#include <cstdlib>
#include <iostream>
int main(int argc,char**argv){
    assert(argc==2);
    int floor=std::atoi(argv[1]),x=0,y=0,refused=0;
    for(int k=1;k<=16;k++){
        int u,v;
        assert(bool(std::cin>>u>>v));
        assert(std::abs(u-x)<=2 && u>=-32 && u<=32);
        assert(v>=-32 && v<=32);
        const int old=y;
        if((k>=4 && v<floor)||std::abs(v-y)>2)refused++;
        else y=v;
        x=u;
        assert(16<=80+y-x && 80+y-x<=144);
        if(k==4)std::cout<<"cut "<<x<<" "<<y<<std::endl;
        if(k>=4)assert(y>=floor);
        assert(std::abs(y-old)<=2);
    }
    std::cout<<"done "<<x<<" "<<y<<" "<<refused<<"\n";
}
