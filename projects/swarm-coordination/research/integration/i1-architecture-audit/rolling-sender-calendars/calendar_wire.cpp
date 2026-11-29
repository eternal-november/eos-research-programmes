#define main upstream_main
#include "upstream_replay.cpp"
#undef main

int main(){
  int cap,n;
  while(std::cin>>cap>>n){
    World w(cap);std::vector<std::pair<int,std::string>> called;
    w.app.callbacks["Base:7"]=[&](auto from,auto,auto,auto v){assert(from=="P");called.emplace_back(int(now*8),v);};
    for(int j=0;j<n;++j){
      int t;std::string k;
      assert(bool(std::cin>>t>>k));
      now=t/8.;w.b.incomingMsgs.push_back({"P","Base",k});w.b.DispatchMessages();
      assert(w.b.incomingMsgs.empty());
    }
    for(const auto &v:called)std::cout<<v.first<<":"<<v.second<<" ";
    std::cout<<'\n';
  }
}
