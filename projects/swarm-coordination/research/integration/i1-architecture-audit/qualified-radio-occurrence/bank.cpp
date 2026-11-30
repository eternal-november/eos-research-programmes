#include "scope.cpp"
#include "enqueue.inc"
int main(int argc, char **argv) {
  assert(argc==5);
  const int cap=std::stoi(argv[1]);
  const std::string when=argv[2], coding=argv[3];
  const bool gate=std::stoi(argv[4]);
  Fixture f(cap);
  const std::string old="0", current=coding=="scoped"?"1":"0";
  bool side=false;
  std::string seen;
  f.w.app.callbacks["Base:7"]=[&](auto from,auto,auto,const auto& data) {
    if(from=="Q"){assert(data=="side");side=true;}
    else {assert(from=="P");seen+=data;}
  };
  int drained=0, removed=0;
  // The early drain is actual native dispatch on an earlier metering window,
  // under the outgoing registry with no new producer code installed.
  if(when=="drain") {
    f.frame(.25,pins(900,40));
    f.w.b.OnMessage({"P","Base",old});
    f.w.b.DispatchMessages();
    assert(f.w.b.incomingMsgs.empty()&&seen==old);
    drained=f.w.state("Base").bytes_received_this_epoch;
    seen.clear();
  }
  f.frame(2.001,pins(900,40));
  f.w.b.OnMessage({"Q","Base","side"});
  if(when=="late"||when=="only-old")f.w.b.OnMessage({"P","Base",old});
  if(when!="only-old")f.w.b.OnMessage({"P","Base",current});
  // Explicitly owned pre-debit admission port. Removal is valid only with
  // registered nonaliasing format and a source fence on the old emission
  // obligation; caller supplies that premise, not the simulated callback.
  if(gate && coding=="scoped") {
    auto &q=f.w.b.incomingMsgs;
    for(auto it=q.begin();it!=q.end();) {
      if(it->src_address()=="P"&&it->dst_address()=="Base"&&it->data()==old) {
        it=q.erase(it); ++removed;
      } else ++it;
    }
  }
  f.w.b.DispatchMessages();
  std::cout<<side<<" "<<(seen.empty()?"-":seen)<<" "
       <<f.w.state("Base").bytes_received_this_epoch<<" "
       <<f.w.state("P").bytes_sent_this_epoch<<" "<<drained<<" "<<removed<<"\n";
}
