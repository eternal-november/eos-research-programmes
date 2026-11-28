#include "sampled.inc"

std::vector<int> localTargets(int alphabet,bool arithmetic){
    std::vector<int> found;
    for(int h=0;h<=56;h+=alphabet){
        bool safe=true;
        for(int common:{8,-16})for(int a=-2;a<=2;++a)for(int b=-2;b<=2;++b)for(int phase=0;phase<4;++phase){
            int ta=nextSample(std::max(arm,36-common-a),4,0);
            int tb=nextSample(std::max(arm,h-common-b),4,phase);
            if(!arithmetic)safe&=bounded({ta,tb})&&protectedOld({ta,tb});
            else{
               auto by=[&](int t){int q=lastSample(t,4,phase);return arm<=q&&h<=q+common+b;};
               safe&=!by(earliest-1)&&by(deadline)&&(ta<=first?by(first):!by(last));
            }
        }
        if(safe)found.push_back(h);
    }
    return found;
}
struct Outcome{bool old,changed,receipt;Pair effects;};
Outcome run(Pair storedOffset,int requestedPhase,bool busy,bool fine,int policy){
    Driver d;EffectCut crit(d);
    const std::array<std::string,2> names{"OldSampleA","OldSampleB"};
    const int shift=2; // modeled authorized constant representation map
    int witnessed=-1;
    Pair offset=storedOffset,phase{0,0},threshold{-1,-1},times{-1,-1};
    for(int i=0;i<2;++i){
       assert(d.w.b.Register(names[i]));d.w.b.endpoints[names[i]+":7"]={{names[i]}};
       d.w.app.callbacks[names[i]+":7"]=[&,i](auto who,auto,auto,const auto& p){
          if(who=="P"){assert(i==1&&p=="prior");return;}
          if(who=="F"){assert(p==std::string(1,char(9)));threshold[i]=int(p[0])*4;return;}
          // Trusted modeled scheduler commits this declared phase/clock
          // change only to the proper receiver's registered decoder.
          assert(who=="Q"&&i==1&&p==std::string(1,char(requestedPhase+1)));
          witnessed=int(p[0])-1;
       };
    }
    const auto send=[&](std::string from,int to,double t,const std::string& value){
        now=t;d.w.b.incomingMsgs.push_back({from,names[to],value});
        d.w.b.DispatchMessages();assert(d.w.b.incomingMsgs.empty());
    };
    if(busy)send("P",1,0,"prior");
    for(int i=0;i<2;++i)send("F",i,.125,std::string(1,char(9)));
    assert(threshold==(Pair{36,36}));
    send("Q",1,.25,std::string(1,char(requestedPhase+1)));
    assert(witnessed==(busy?-1:requestedPhase));
    const auto candidates=localTargets(fine?1:4,policy!=1);
    bool changed=false;
    if(witnessed>=0 && (policy==2||!candidates.empty())){
       changed=true;phase[1]=witnessed;
       offset[1]+=shift;
       // Both comparators translate the coordinate properly. Only the
       // qualified one also reselects for the moved sampling grid.
       threshold[1]=(policy==2?36:candidates.front())+shift;
    }
    d.durable[Radio::D]["diagnostic"]=diag;
    const auto old=crit.prepare();
    bool delivered=false;
    for(int q=16;q<=80;++q){
       for(int i=0;i<2;++i)
          if(times[i]<0&&q%4==phase[i]&&q+offset[i]>=threshold[i])times[i]=q;
       if(q==first||q==last){
          crit.lackingPose.clear();
          for(int i=0;i<2;++i)if(q==first?times[i]<0:times[i]>=0)crit.lackingPose.insert(names[i]);
          if(!delivered)delivered=crit.commit(old,q*15625);
       }
    }
    assert(delivered==protectedOld(times));
    return {delivered,changed,witnessed>=0,times};
}
int main(){
    assert((localTargets(1,true)==std::vector<int>{35}));
    assert(localTargets(1,true)==localTargets(1,false)&&localTargets(4,true).empty());
    int scope=0,old=0,changed=0,retained=0,wrong=0,phaseWitness=0;
    worlds(4,2,true,[&](Pair offset,Pair){
        for(int ph=0;ph<4;++ph)for(bool busy:{false,true})for(bool fine:{false,true}){
            auto s=run(offset,ph,busy,fine,0),d=run(offset,ph,busy,fine,1),r=run(offset,ph,busy,fine,2);
            assert(s.old&&s.old==d.old&&s.effects==d.effects&&s.changed==d.changed);
            assert(bounded(s.effects)&&s.changed==(!busy&&fine));
            assert(s.receipt==!busy);
            ++scope;old+=s.old;changed+=s.changed;retained+=!s.changed;wrong+=!r.old;
            if(!r.old&&!busy&&fine){assert(s.changed);++phaseWitness;}
        }
    });
    assert(scope==800&&old==800&&changed==200&&retained==600&&wrong>0&&phaseWitness>0);
    std::cout<<"native aligned-leg comparisons "<<scope<<" protected "<<old<<" safe sampler changes "<<changed
      <<" retained old sampler "<<retained<<" mere-coordinate old misses "<<wrong
      <<" repaired after actual phase receipt "<<phaseWitness<<"\n";
}
