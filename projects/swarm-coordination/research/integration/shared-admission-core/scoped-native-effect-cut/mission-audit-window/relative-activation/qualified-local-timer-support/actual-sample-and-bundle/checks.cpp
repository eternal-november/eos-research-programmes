#include "temporal_parent.inc"
using Pair=std::array<int,2>;
constexpr int first=32,last=48,earliest=24,deadline=72,arm=8;

int lastSample(int q,int p,int ph){
    int r=(q-ph)%p;if(r<0)r+=p;
    return q-r;
}
int nextSample(int q,int p,int ph){
    const int b=lastSample(q,p,ph);
    return b==q?b:b+p;
}
bool protectedOld(Pair t){
    return ((t[0]>=0&&t[0]<=first)&&(t[1]>=0&&t[1]<=first))
        || ((t[0]<0||t[0]>last)&&(t[1]<0||t[1]>last));
}
bool bounded(Pair t){return earliest<=std::min(t[0],t[1])&&std::max(t[0],t[1])<=deadline;}
Pair direct(const Pair& delta,const Pair& phase,int p,int h){
    return {nextSample(std::max(arm,h-delta[0]),p,phase[0]),
            nextSample(std::max(arm,h-delta[1]),p,phase[1])};
}
bool projected(Pair delta,Pair phase,int p,int h){
    bool noEarly=true,onTime=true,allEarly=true,allLate=true;
    for(unsigned i=0;i<2;++i){
       auto before=[&](int t){
          const int lastRead=lastSample(t,p,phase[i]);
          return arm<=lastRead && h<=lastRead+delta[i];
       };
       noEarly&=!before(earliest-1);
       onTime&=before(deadline);
       allEarly&=before(first);
       allLate&=!before(last);
    }
    return noEarly&&onTime&&(allEarly||allLate);
}

template<class A> void worlds(int p,int error,bool aligned,A f){
    for(int common:{8,-16})
    for(int a=-error;a<=error;++a)for(int b=-error;b<=error;++b)
    for(int x=0;x<(aligned?1:p);++x)for(int y=0;y<(aligned?1:p);++y)
        f(Pair{common+a,common+b},Pair{x,y});
}
std::vector<int> solve(int p,int error,bool aligned,int grid,bool arithmetic){
    std::vector<int> out;
    // Deadline and one allowed -16 offset history imply h <= 56.
    for(int h=0;h<=deadline-16;h+=grid){
        bool ok=true;
        worlds(p,error,aligned,[&](Pair d,Pair ph){
           if(arithmetic)ok&=projected(d,ph,p,h);
           else{const auto t=direct(d,ph,p,h);ok&=bounded(t)&&protectedOld(t);}
        });
        if(ok)out.push_back(h);
    }
    return out;
}
struct Answer{Pair t;bool audit;};
Answer native(Pair delta,Pair phase,int p,int h,int missing){
    Driver d;EffectCut x(d);
    const std::array<std::string,2> names{"SampleA","SampleB"};
    Pair stored{-1,-1},times{-1,-1};
    for(int i=0;i<2;++i){
        assert(d.w.b.Register(names[i]));d.w.b.endpoints[names[i]+":7"]={{names[i]}};
        d.w.app.callbacks[names[i]+":7"]=[&,i](auto who,auto,auto,const auto& v){
            if(who=="P"){assert(i==missing&&v=="prior!");return;}
            assert(who=="F"&&v.size()==1&&v[0]==h);stored[i]=v[0];
        };
    }
    if(missing>=0){
        now=0;
        d.w.b.incomingMsgs.push_back({"P",names[missing],"prior!"});
        d.w.b.DispatchMessages();
        assert(d.w.state(names[missing]).bytes_received_this_epoch==6);
    }
    now=.125;
    for(int i=0;i<2;++i)d.w.b.incomingMsgs.push_back({"F",names[i],std::string(1,char(h))});
    d.w.b.DispatchMessages();
    assert(d.w.b.incomingMsgs.empty()&&d.w.state("F").bytes_sent_this_epoch==2);
    for(int i=0;i<2;++i)assert(stored[i]==(i==missing?-1:h));
    d.durable[Radio::D]["diagnostic"]=diag;
    const auto pold=x.prepare();
    bool old=false;
    for(int q=arm;q<=deadline+8;++q){
       for(int i=0;i<2;++i)
          if(stored[i]>=0&&times[i]<0&&q%p==phase[i]&&q+delta[i]>=stored[i])times[i]=q;
       if(q==first||q==last){
          x.lackingPose.clear();
          for(int i=0;i<2;++i)if(q==first?times[i]<0:times[i]>=0)x.lackingPose.insert(names[i]);
          if(!old)old=x.commit(pold,q*15625);
       }
    }
    assert(old==protectedOld(times));
    return {times,old};
}
int main(){
    unsigned checks=0;
    for(int p:{1,2,4,8})for(int e=0;e<=4;++e)for(bool aligned:{true,false})for(int grid:{1,4,8}){
        assert(solve(p,e,aligned,grid,true)==solve(p,e,aligned,grid,false));++checks;
    }
    assert((solve(4,2,true,1,true)==std::vector<int>{35,36,37,38}));
    assert((solve(4,2,true,4,true)==std::vector<int>{36}));
    assert((solve(4,2,false,1,true)==std::vector<int>{35}));
    assert(solve(4,2,false,4,true).empty());
    assert((solve(4,3,true,1,true)==std::vector<int>{36,37}));
    assert(solve(4,3,false,1,true).empty());
    assert(solve(4,4,true,1,true).empty());
    int nativeValid=0,coarseFailures=0,insufficient=0,auditOnly=0;
    worlds(4,2,false,[&](Pair d,Pair ph){
       auto a=native(d,ph,4,35,-1), b=native(d,ph,4,36,-1);
       assert(a.t==direct(d,ph,4,35)&&b.t==direct(d,ph,4,36));
       assert(a.audit&&bounded(a.t));++nativeValid;
       coarseFailures+=!b.audit||!bounded(b.t);
    });
    for(int common:{8,-16})for(int who:{0,1}){
        const auto c=native({common,common},{0,0},4,35,who);
        assert(c.t[who]<0&&!bounded(c.t));
        ++insufficient;auditOnly+=c.audit;
    }
    assert(checks==120&&nativeValid==800&&coarseFailures>0&&insufficient==4&&auditOnly==2);
    std::cout<<"sampler-grid comparisons "<<checks<<" exact fine native cases "<<nativeValid
             <<" stale coarse bundle misses "<<coarseFailures
             <<" partial arms "<<insufficient<<" partial with old audit "<<auditOnly<<"\n";
}
