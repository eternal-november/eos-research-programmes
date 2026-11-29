#define main pinned_earlier_baseline
#include "upstream_replay.cpp"
#undef main
int main(){
  World w(64); Ref oracle{64,{},{}};
  std::string arrived;
  w.app.callbacks["Base:7"]=[&](auto s,auto,auto,auto v){arrived=s+":Base:"+v;};
  auto debit=[&](){return w.state("Base").bytes_received_this_epoch;};
  auto send=[&](const std::string&src,const std::string&bytes,bool path){
    arrived.clear();
    const auto proof=oracle.send(src,"Base",bytes.size(),now,path).second;
    w.path_available=path;
    w.b.incomingMsgs.push_back({src,"Base",bytes});
    w.b.DispatchMessages();
    assert(w.b.incomingMsgs.empty());
    assert(proof==!arrived.empty() && debit()==Ref::valid(oracle.rx["Base"],now));
    assert(w.state(src).bytes_sent_this_epoch==Ref::valid(oracle.tx[src],now));
  };
  bool held=false;
  std::string op,src,data; unsigned t,good,last=0;
  while(std::cin>>op>>t>>src>>data>>good){
    assert(t>=last);last=t;now=t/8.;
    arrived.clear();
    std::string result="-";
    if(op=="observe"||op=="reserve"){
      if(op=="reserve"&&debit()<64)held=true;
      result=debit()<64?"room":"full";
    }else if(op=="release"){
      assert(held&&t==9);
      held=false;
      result="released";
    }else if(op=="work"){
      assert((src=="P"&&t==8&&data.size()==62)||(src=="P"&&t==9&&data=="d"));
      send(src,data,good);
    }else if(op=="rival"){
      assert(src=="P"&&data=="r"&&t==9);
      if(held&&debit()+2>64)result="withheld";
      else send(src,data,good);
    }else if(op=="ack"){
      assert(t==10&&(src=="P"||src=="Q")&&data=="c");
      send(src,data,good);
      if(!arrived.empty())held=false;
    }else assert(false);
    if(!arrived.empty())result=arrived;
    std::cout<<result<<" "<<debit()<<" "<<held<<std::endl;
  }
}
