#include "scope.cpp"
#include "enqueue.inc"
int main(int argc,char **argv){
  assert(argc==4);
  unsigned cap=std::stoi(argv[1]);
  bool connected=std::stoi(argv[2]);
  std::string data=argv[3], seen;
  bool side=false;
  assert(data.size()==1);
  Fixture f(cap);
  f.w.app.callbacks["Base:7"]=[&](auto src,auto,auto,const auto &x){
    if(src=="Q"){assert(x=="side");side=true;}
    else{assert(src=="P");seen+=x;}
  };
  f.frame(2.001,pins(connected?900:2000,40));
  f.w.b.OnMessage({"Q","Base","side"});
  f.w.b.OnMessage({"P","Base",data});
  f.w.b.DispatchMessages();
  std::cout<<side<<" "<<(seen.empty()?"-":seen)<<" "
    <<f.w.state("Base").bytes_received_this_epoch<<" "
    <<f.w.state("P").bytes_sent_this_epoch<<"\n";
}
