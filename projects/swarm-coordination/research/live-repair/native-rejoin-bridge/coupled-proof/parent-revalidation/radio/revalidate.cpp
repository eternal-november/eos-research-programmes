#include "scope.cpp"
#include "enqueue.inc"
#include "unregister.inc"
#include "bind.inc"
#include <utility>
#include <string>
#include <iostream>

int main(int argc,char** argv){
  assert(argc==10);
  const bool existing_out=std::string(argv[8])=="old-out";
  const std::string pull_path=argv[9];
  assert(pull_path=="clear"||pull_path=="request-lost"||pull_path=="reply-lost");
  const int cap=std::stoi(argv[1]);
  const std::string repair=argv[2],n1=argv[3],n2=argv[4],parent_mode=argv[5],wire_mode=argv[7];
  assert(repair=="stable"||repair=="before-first-view"||repair=="after-first-view"||repair=="rebind-and-return");
  assert(parent_mode=="earlier"||parent_mode=="later"||parent_mode=="lost");
  assert(wire_mode=="split"||wire_mode=="split-parent-first"||wire_mode=="bundled"||wire_mode=="pull"||wire_mode=="hedge");
  const bool combined=wire_mode=="bundled"||wire_mode=="pull"||wire_mode=="hedge";
  const double before=std::string(argv[6])=="early-slot"?0.125:0.4;
  Fixture f(cap);
  auto far=f.w.b.team->at("Far");
  auto relay=std::make_shared<TeamNode>();
  relay->name="T";relay->radio=far->radio;
  f.w.b.team->emplace("T",relay);
  auto frame=[&](double t,bool erased=false,bool qloss=false){
    auto z=pins(900,40);
    z.push_back({"T",{{erased?2000:20}}});
    if(qloss)for(auto& m:z)if(m.id=="J")m={"J",{{2000}}};
    for(auto q=z.begin();q!=z.end();){
      if(!f.w.b.team->count(q->id))q=z.erase(q);else++q;
    }
    f.frame(t,z);
  };
  assert(f.w.b.Bind("P","O:7")&&f.w.b.Bind("Far","S:7")
      &&f.w.b.Bind("Base","I:7")&&f.w.b.Bind("Base","Proof:7")&&f.w.b.Bind("Base","Parent:7")&&f.w.b.Bind("T","Coll:7")&&f.w.b.Bind("J","Ask:7")&&f.w.b.Bind("Q","Prior:7"));
  int old=0,second=0,side=0,parent=0,collected=0,parent_tx=0;
  int old_out=0,requested=0,ask_tx=0,reply_tx=0;
  bool request_live=false;std::string receipt="-";
  f.w.app.callbacks["Prior:7"]=[&](auto src,auto,auto,const auto& x){assert(src=="Base"&&x=="d"&&!old_out);old_out=1;};
  f.w.app.callbacks["Ask:7"]=[&](auto src,auto,auto,const auto& x){
    assert(src=="Base"&&x=="?"&&!requested);requested=1;
  };
  f.w.app.callbacks["O:7"]=[&](auto src,auto,auto,const auto& x){assert(src=="Q"&&x=="v"&&old==0);old=1;};
  f.w.app.callbacks["I:7"]=[&](auto src,auto,auto,const auto& x){assert(src=="T"&&x=="side"&&side==0);side=1;};
  f.w.app.callbacks["S:7"]=[&](auto src,auto,auto,const auto& x){assert(src=="Base"&&x=="work"&&second==0);second=now<2?2:3;};
  f.w.app.callbacks["Proof:7"]=[&](auto src,auto,auto,const auto& x){assert(src=="T"&&receipt=="-");receipt=x;
    if(x=="a"||x=="b"||x=="c"){assert(collected&&old==1);parent=1;}};
  f.w.app.callbacks["Parent:7"]=[&](auto src,auto,auto,const auto& x){
    assert(src=="J"&&x=="1"&&old==1);
    if(request_live)assert(requested);
    parent=1;
  };
  f.w.app.callbacks["Coll:7"]=[&](auto src,auto,auto,const auto& x){assert(src=="J"&&x=="1"&&old==1);collected=1;};
  assert(f.w.b.Unregister("P")&&f.w.b.Bind("J","O:7"));
  assert(f.w.b.Unregister("Far"));
  frame(before);f.w.b.OnMessage({"T","I","side"});f.w.b.DispatchMessages();assert(side==1);
  f.w.b.team->emplace("Far",far);assert(f.w.b.Bind("Far","S:7"));
  // The old outstanding work really settles first on the same budget.
  frame(1.051);f.w.b.OnMessage({"Q","O","v"});f.w.b.DispatchMessages();assert(old==1);
  int generation=2;
  auto owner=[&](){
    auto &r=f.w.b.endpoints.at("S:7");assert(r.size()==1);
    return r.front().address=="J"?'J':'F';
  };
  auto token=[&](){
    return generation==2?'F':generation==3?'J':'R';
  };
  auto second_update=[&](){
    assert(owner()=='F'&&old==1&&side==1);
    assert(f.w.b.Unregister("Far"));
    f.w.b.team->emplace("Far",far);
    assert(f.w.b.Bind("J","S:7")&&owner()=='J');
    generation=3;
    if(repair=="rebind-and-return"){
      auto j=f.w.b.team->at("J");
      assert(f.w.b.Unregister("J"));
      f.w.b.team->emplace("J",j);
      assert(f.w.b.Bind("J","O:7")&&f.w.b.Bind("J","Ask:7")&&f.w.b.Bind("Far","S:7"));
      assert(owner()=='F'&&old==1);
      generation=4;
    }
  };
  auto value_held=[](const std::string& p){
    if(p=="a")return std::string("F");
    if(p=="b")return std::string("J");
    if(p=="c")return std::string("R");
    return p;
  };
  auto notice=[&](double t,const std::string& status){
    assert(status=="current"||status=="lost"||status=="stale");
    char data=status=="stale"?'f':token();
    if(combined&&collected&&status!="stale")data=data=='F'?'a':data=='J'?'b':'c';
    std::string proof(1,data);
    frame(t,status=="lost");receipt="-";
    f.w.b.OnMessage({"T","Proof",proof});f.w.b.DispatchMessages();
    auto& radio=f.w.state("T").bytes_sent;
    bool tx=!radio.empty()&&radio.back().first==t&&radio.back().second==1;
    std::cout<<receipt<<" "<<tx<<std::endl;
    return receipt;
  };
  auto survey_parent=[&](double t,bool lost){
    frame(t,false,lost);
    f.w.b.OnMessage({"J",combined?"Coll":"Parent","1"});f.w.b.DispatchMessages();
    const auto& paid=f.w.state("J").bytes_sent;
    parent_tx+=!paid.empty()&&paid.back().first==t&&paid.back().second==1;
  };
  auto attempt=[&](double t,const std::string& known,const std::string& cached="-"){
    frame(t);
    std::string decision;assert(std::cin>>decision);
    bool held=false;
    if(decision!="-"){
      assert(parent&&(decision==value_held(known)||decision==value_held(cached))&&(decision=="J"||decision=="F"||decision=="R"));
      if(decision[0]!=token())held=true;
      else{f.w.b.OnMessage({"Base","S","work"});f.w.b.DispatchMessages();}
    }
    const auto& radio=f.w.state("Base").bytes_sent;
    bool tx=!radio.empty()&&radio.back().first==t&&radio.back().second==4;
    std::cout<<second<<" "<<int(held)<<" "<<tx<<std::endl;
    return held;
  };
  if(repair=="before-first-view")second_update();
  if(parent_mode=="earlier"&&wire_mode!="split")survey_parent(1.1,false);
  auto one=notice(1.176,n1);
  if(parent_mode=="earlier"&&wire_mode=="split")survey_parent(1.225,false);
  std::cout<<parent<<std::endl;
  if(repair=="after-first-view"||repair=="rebind-and-return")second_update();
  bool first_held=attempt(1.301,one);
  if(existing_out){frame(1.570);f.w.b.OnMessage({"Base","Prior","d"});f.w.b.DispatchMessages();assert(old_out);}
  if(parent_mode!="earlier")survey_parent(2.051,parent_mode=="lost");
  auto two=notice(2.176,n2);
  std::cout<<parent<<std::endl;
  if(wire_mode=="pull"){
    // After the refresh, use only Base-local deliveries and its own sender budget.
    // A radio request can itself consume the bytes needed for the useful effect.
    frame(2.200);
    unsigned out=0;
    for(const auto& x:f.w.state("Base").bytes_sent)
      if(x.first>=2.200-1.0)out+=x.second;
    std::cout<<out<<std::endl;
    std::string ask;assert(std::cin>>ask&&(ask=="?"||ask=="-"));
    if(ask=="?"){
      assert(!parent&&!second&&out+5<=unsigned(cap));
      assert(value_held(two)=="F"||value_held(two)=="J"||value_held(two)=="R"||
        (!first_held&&(value_held(one)=="F"||value_held(one)=="J"||value_held(one)=="R")));
      request_live=true;
      frame(2.201,false,pull_path=="request-lost");
      f.w.b.OnMessage({"Base","Ask","?"});f.w.b.DispatchMessages();
      const auto& bb=f.w.state("Base").bytes_sent;
      ask_tx=!bb.empty()&&bb.back().first==2.201&&bb.back().second==1;
      if(requested&&old){
        frame(2.225,false,pull_path=="reply-lost");
        f.w.b.OnMessage({"J","Parent","1"});f.w.b.DispatchMessages();
        const auto& jb=f.w.state("J").bytes_sent;
        reply_tx=!jb.empty()&&jb.back().first==2.225&&jb.back().second==1;
      }
    }
    std::cout<<parent<<" "<<requested<<" "<<ask_tx<<" "<<reply_tx<<std::endl;
  }
  if(wire_mode=="hedge"){
    // An ordinary eager second path, with no access to Base deliveries.
    // Emitting a duplicate receipt is harmless to identity, not free on air.
    frame(2.225,false,pull_path=="reply-lost");
    assert(old);
    f.w.b.OnMessage({"J","Parent","1"});f.w.b.DispatchMessages();
    const auto& jb=f.w.state("J").bytes_sent;
    reply_tx=!jb.empty()&&jb.back().first==2.225&&jb.back().second==1;
    std::cout<<parent<<" "<<reply_tx<<std::endl;
  }
  attempt(2.301,two,first_held?"-":one);
  assert(f.w.b.incomingMsgs.empty()&&old==1&&side==1&&old_out==int(existing_out));
  std::cout<<old<<" "<<side<<" "<<second<<" "<<int(first_held)<<" "<<parent_tx<<" "<<collected<<std::endl;
}
