#define main upstream_main
#include "upstream_replay.cpp"
#undef main
int main(int argc,char** argv) {
  assert(argc==2);
  World w(std::stoi(argv[1]));
  std::string result;
  w.app.callbacks["Base:7"]=[&](auto src,auto dst,auto port,auto value) {
    assert(src=="P"&&dst=="Base"&&port==7);
    assert(result.empty());
    result=value;
  };
  unsigned t,good; std::string key;
  while(std::cin>>t>>good>>key) {
    now=t/8.;w.path_available=bool(good);
    assert(key.size()==1);
    result.clear();
    w.b.incomingMsgs.push_back({"P","Base",key});
    w.b.DispatchMessages();
    assert(w.b.incomingMsgs.empty());
    auto& tx=w.state("P");
    auto& rx=w.state("Base");
    std::cout<<(result.empty()?"-":result)<<" "<<tx.bytes_sent_this_epoch<<" "<<rx.bytes_received_this_epoch<<std::endl;
  }
}
