// Pinned native dispatch/receive accounting. Civil report schedule fixture.
#define main predecessor_main
#include "upstream_replay.cpp"
#undef main

int main(int argc,char** argv){
  assert(argc==4);
  const unsigned world=std::stoul(argv[1]);
  const std::string plan=argv[2], age=argv[3];
  assert(world<8 && (plan=="main"||plan=="spill") &&
         (age=="edge"||age=="old"));
  World w(3);
  for(auto id:{"A","B","C","D","Warm","Spill"}){
    auto n=std::make_shared<TeamNode>();
    n->name=id;
    n->radio=w.b.team->at("P")->radio;
    w.b.team->emplace(id,n);
    w.b.endpoints[std::string(id)+":7"]={{id}};
  }
  std::map<std::string,std::pair<std::string,int>> seen;
  for(std::string r:{"Base","Spill"})
    w.app.callbacks[r+":7"]=[&,r](auto from,auto,auto,auto body){
      assert(body.size()==1 && seen.emplace(from,std::make_pair(r,int(now*16))).second);
    };
  std::vector<std::tuple<int,std::string,std::string>> due;
  due.emplace_back(age=="edge"?8:7,"Warm","Base");
  for(int j=0;j<3;++j){
    std::string id(1,'A'+j);
    int at=((world>>j)&1)?24:56+j*32;
    due.emplace_back(at,id,(j==2&&plan=="spill")?"Spill":"Base");
  }
  due.emplace_back(152,"D","Base");
  std::sort(due.begin(),due.end());
  for(const auto& [tick,src,dst]:due){
    now=tick/16.0;
    w.b.incomingMsgs.push_back({src,dst,std::string(1,src[0])});
    w.b.DispatchMessages();
    assert(w.b.incomingMsgs.empty());
    const auto& tx=w.state(src).bytes_sent;
    assert(!tx.empty());
    if(auto it=seen.find(src);it!=seen.end()){
      assert(it->second==std::make_pair(dst,tick));
      std::cout<<src<<"@"<<dst<<":"<<tick<<" ";
    }else std::cout<<src<<" missed:" <<tick<<" ";
  }
  std::cout<<"\n";
}
