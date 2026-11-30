#include "scope.cpp"
#include "enqueue.inc"
int main(int argc,char **argv){
  assert(argc==8);
  unsigned cap=std::stoi(argv[1]);
  const bool one=std::stoi(argv[2]),two=std::stoi(argv[3]),replicate=std::stoi(argv[4]);
  const bool separate=std::stoi(argv[5]);
  std::string data=argv[6], separate_value=argv[7], r1="-", r2="-", got="-", sender="-", cue="-";
  assert(data=="0"||data=="1");
  Fixture f(cap);
  bool diag=false;
  f.w.b.endpoints["P:7"]={{"P"}};
  f.w.b.endpoints["J:7"]={{"J"}};
  f.w.app.callbacks["P:7"]=[&](auto src,auto,auto,const auto &v){ assert(src=="Base"&&v==data);r1=v; };
  f.w.app.callbacks["J:7"]=[&](auto src,auto,auto,const auto &v){ assert(src=="Base"&&v==data);r2=v; };
  f.w.app.callbacks["Base:7"]=[&](auto src,auto,auto,const auto &v){
    if(src=="Q"&&v=="side")diag=true;
    else if(src=="Q"){assert(separate&&v==separate_value);cue=v;}
    else if(got=="-"){assert(v==data);got=v;sender=src;}
  };
  f.frame(.25,pins(900,40));
  f.w.b.OnMessage({"Base","P",data});
  if(replicate)f.w.b.OnMessage({"Base","J",data});
  f.w.b.DispatchMessages();
  const auto early=f.w.state("Base").bytes_sent_this_epoch;
  assert(r1==data && r2==(replicate?data:"-"));
  assert(early==1+replicate);
  f.frame(2.001,pins(one?900:2000,two?40:2000));
  f.w.b.OnMessage({"Q","Base","side"});
  if(r1!="-")f.w.b.OnMessage({"P","Base",r1});
  if(r2!="-")f.w.b.OnMessage({"J","Base",r2});
  if(separate)f.w.b.OnMessage({"Q","Base",separate_value});
  f.w.b.DispatchMessages();
  const auto tx=f.w.state("P").bytes_sent_this_epoch+f.w.state("J").bytes_sent_this_epoch
     +f.w.state("Q").bytes_sent_this_epoch;
  std::cout<<diag<<" "<<sender<<" "<<got<<" "<<cue<<" "<<early<<" "<<tx<<" "
    <<f.w.state("Base").bytes_received_this_epoch<<"\n";
}
