#include "scope.cpp"
#include "enqueue.inc"
int main(int argc,char** argv) {
  assert(argc==5);
  auto cap=std::stoi(argv[1]);
  bool send=std::stoi(argv[2]), closure_first=std::stoi(argv[3]), contact=std::stoi(argv[4]);
  Fixture f(cap);
  bool received=false, turn_receipt=false;
  f.w.app.callbacks["Base:7"]=[&](auto src,auto,auto,const auto& packet) {
      if(src=="P"&&packet=="C8") received=true;
      if(src=="Q"&&packet=="side") turn_receipt=true;
  };
  f.frame(1.0,pins(contact?900:2000,40));
  if(send&&closure_first) f.w.b.OnMessage({"P","Base","C8"});
  f.w.b.OnMessage({"Q","Base","side"});
  if(send&&!closure_first) f.w.b.OnMessage({"P","Base","C8"});
  f.w.b.DispatchMessages();
  assert(f.w.b.incomingMsgs.empty());
  std::cout<<received<<" "<<turn_receipt<<" "<<f.w.state("Base").bytes_received_this_epoch
           <<" "<<f.w.state("P").bytes_sent_this_epoch<<std::endl;
}
