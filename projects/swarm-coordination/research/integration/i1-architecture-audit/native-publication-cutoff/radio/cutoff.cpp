#include "scope.cpp"
#include "enqueue.inc"
#include "bind.inc"
int main(int argc,char** argv){
  assert(argc==3);
  const std::string token=argv[1];
  const int pose=std::stoi(argv[2]);
  assert((token=="-"||token=="e"||token=="f")&&(pose==900||pose==2000));
  Fixture f(4);
  int side=0;
  std::string observed="-";
  assert(f.w.b.Bind("P","V:7"));
  f.w.app.callbacks["V:7"]=[&](auto s,auto,auto,const auto& p){
    assert(s=="Q"&&(p=="e"||p=="f")&&observed=="-");
    observed=p;
  };
  f.w.app.callbacks["Far:7"]=[&](auto s,auto,auto,const auto& p){
    assert(s=="Base"&&p=="side"&&side==0);
    ++side;
  };
  f.frame(1.,pins(pose,40));
  if(token!="-") f.w.b.OnMessage({"Q","V",token});
  f.w.b.OnMessage({"Base","Far","side"});
  f.w.b.DispatchMessages();
  assert(f.w.b.incomingMsgs.empty()&&side==1);
  int sender=f.w.state("Q").bytes_sent_this_epoch;
  int receipt=f.w.state("P").bytes_received_this_epoch;
  int other=f.w.state("Far").bytes_received_this_epoch;
  std::cout<<observed<<' '<<side<<' '<<sender<<' '<<receipt<<' '<<other<<'\n';
}
