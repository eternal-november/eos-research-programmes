#include "scope.cpp"
#include "enqueue.inc"
int main(int argc,char **argv){
 assert(argc==6);
 unsigned cap=std::stoi(argv[1]);
 bool reach=std::stoi(argv[2]),old=std::stoi(argv[3]),retired=std::stoi(argv[4]);
 std::string value=argv[5],cue="-"; bool diagnostic=false,previous=false;
 Fixture f(cap);
 f.w.app.callbacks["Base:7"]=[&](auto src,auto,auto,const auto& data){
  if(src=="Q"){assert(data=="side");diagnostic=true;}
  else if(src=="J"){assert(data=="j");previous=true;}
  else {assert(src=="P"&&data==value&&cue=="-");cue=data;}
 };
 f.frame(2.001,pins(reach?900:2000,40));
 f.w.b.OnMessage({"Q","Base","side"});
 if(old)f.w.b.OnMessage({"J","Base","j"});
 f.w.b.OnMessage({"P","Base",value});
 if(retired) {
  auto &q=f.w.b.incomingMsgs;
  for(auto it=q.begin();it!=q.end();) {
   if(it->src_address()=="J"&&it->dst_address()=="Base"&&it->data()=="j")it=q.erase(it);
   else ++it;
  }
 }
 f.w.b.DispatchMessages();
 std::cout<<diagnostic<<" "<<previous<<" "<<cue<<" "
    <<f.w.state("Base").bytes_received_this_epoch<<" "
    <<f.w.state("J").bytes_sent_this_epoch<<" "<<f.w.state("P").bytes_sent_this_epoch<<"\n";
}
