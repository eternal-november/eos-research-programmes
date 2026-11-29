#define main earlier_baseline
#include "upstream_replay.cpp"
#undef main
#include <iostream>

int main(int argc, char**argv) {
  assert(argc==2);
  auto parsed=std::stoul(argv[1]);
  assert(parsed==8||parsed==10);
  const auto cap=static_cast<unsigned>(parsed);
  World w(cap); Ref ref{cap,{},{}}; std::string received;
  w.app.callbacks["Base:7"]=[&](auto,auto,auto,auto v){received=v;};
  auto debit=[&](){return w.state("Base").bytes_received_this_epoch;};
  auto send=[&](std::string sender,std::string value,bool path) {
    const auto expect=ref.send(sender,"Base",value.size(),now,path);
    w.path_available=path; received.clear();
    w.b.incomingMsgs.push_back({sender,"Base",value});
    w.b.DispatchMessages();
    assert(w.b.incomingMsgs.empty());
    assert((!received.empty())==expect.second);
    assert(w.state(sender).bytes_sent_this_epoch==ref.valid(ref.tx[sender],now));
    // All admitted arrivals in this replay share one receive window.
    assert(debit()==ref.valid(ref.rx["Base"],now));
    return received;
  };
  bool hold=false;
  std::string event; unsigned t; std::string value; unsigned path;
  while (std::cin>>event>>t>>value>>path) {
    assert(now<=t/8.0);
    now=t/8.0;
    std::string ans;
    if (event=="work") {
      assert((t==4&&value=="s0")||(t==5&&value=="keep"));
      assert(!hold);
      ans=send("P",value,path);
    } else if (event=="look") {
      assert(t==7 && value=="-" && path==1);
      ans=debit()+2<=cap?"room":"full";
    } else if (event=="reserve") {
      assert((t==7||t==8) && value=="-" && path==1);
      assert(!hold);
      hold=debit()+2<=cap;
      ans=hold?"held":"full";
    } else if (event=="rival") {
      assert(t==8 && value=="xx" && path==1);
      if (hold && debit()+2+value.size()>cap) ans="held-out";
      else ans=send("P",value,path);
    } else if (event=="result") {
      assert(t==10 && (value=="o0" || value=="n1" || value=="n2"));
      ans=send("Q",value,path);
      if (!ans.empty()) hold=false;
    } else {
      assert(false);
    }
    std::cout<<(ans.empty()?"-":ans)<<" "<<debit()<<" "<<hold<<std::endl;
  }
}
