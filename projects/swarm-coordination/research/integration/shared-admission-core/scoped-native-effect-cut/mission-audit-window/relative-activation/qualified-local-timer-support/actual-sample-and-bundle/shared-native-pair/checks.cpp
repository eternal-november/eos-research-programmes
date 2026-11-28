#include "temporal_parent.inc"
using Pair=std::array<int,2>;
int priorAt(int prior,int t){return t<=8?prior:0;}
bool sendable(int size,int prior,int t){return size+priorAt(prior,t)<=6;}
std::vector<int> local(const std::vector<int>& cuts,int n,int debt){
    std::vector<int> z;
    for(int t:cuts)if(sendable(n,debt,t))z.push_back(t);
    return z;
}
bool together(int a,int b,int t,int u,int prior){
    return sendable(a,prior,t)&&sendable(b,prior,u)&&
            (std::abs(t-u)>8 || a+b+priorAt(prior,std::max(t,u))<=6);
}
Pair decide(const std::vector<int>& l,const std::vector<int>& r,int a,int b,int prior){
    if(l.empty()||r.empty())return {-1,-1};
    Pair earlyLate{l.front(),r.back()},lateEarly{l.back(),r.front()};
    for(auto [t,u]:{earlyLate,lateEarly})
        if(together(a,b,t,u,prior))return {t,u};
    return {-1,-1};
}
bool direct(const std::vector<int>& l,const std::vector<int>& r,int a,int b,int prior){
    for(int t:l)for(int u:r)if(together(a,b,t,u,prior))return true;
    return false;
}
void execution(int prior,int a,int b,Pair q){
    Driver d;
    if(prior)assert(d.wire(Radio::D,"Q",std::string(prior,'p'),0));
    std::array<int,2> order{0,1};
    if(q[1]<q[0])std::swap(order[0],order[1]);
    const std::array<std::string,2> dest{"Aux","Base"};
    const std::array<std::string,2> bytes{std::string(a,'a'),std::string(b,'b')};
    if(q[0]>=0)for(int j:order)
        assert(d.wire(Radio::D,dest[j],bytes[j],125000*q[j]));
    for(int j=0;j<2;++j)
        assert(d.presented[dest[j]].empty()==(q[0]<0));
    // Independently owned later message survives either result. Its
    // receiver has at most five bytes of frozen prior work.
    const int after=std::max({q[0],q[1],16})+1;
    assert(d.wire(Radio::F,"Q","z",125000*after));
}
int main(){
    const std::vector<std::vector<int>> options{{2},{4},{6,9},{4,12},{4,13},{7,10,15}};
    int n=0,safe=0,locally=0,impossible=0;
    for(int prior=0;prior<=5;++prior)for(int a=1;a<=5;++a)for(int b=1;b<=5;++b)
    for(const auto& x:options)for(const auto& y:options){
        auto l=local(x,a,prior),r=local(y,b,prior);
        const auto offer=decide(l,r,a,b,prior);
        assert((offer[0]>=0)==direct(x,y,a,b,prior));
        execution(prior,a,b,offer);++n;
        safe+=offer[0]>=0;
        locally+=!l.empty()&&!r.empty();
        impossible+=!l.empty()&&!r.empty()&&offer[0]<0;
    }
    assert(!together(3,4,4,12,0)); // equality preserves the earlier debit
    assert(together(3,4,4,13,0));
    // Strong native discriminator: both independently optimum local
    // results cannot be claimed in one actual trace at exactly one second.
    {
      Driver d;
      assert(d.wire(Radio::D,"Aux","aaa",500000));
      now=1.5;
      d.w.b.incomingMsgs.push_back({"D","Base","bbbb"});
      d.w.b.DispatchMessages();
      assert(d.w.b.incomingMsgs.empty()&&d.presented["Base"].empty());
      assert(d.wire(Radio::F,"Q","z",1625000));
    }
    assert(n==5400&&impossible>0);
    std::cout<<"joint native scheduling cases "<<n<<" real paired delivery "<<safe
        <<" both individually feasible "<<locally<<" individually feasible but jointly impossible "
        <<impossible<<" exact-one-second physical control 1\n";
}
