#include "original.inc"

// Native validator and update body; the claim port and named physical
// edges are an authored adapter. Nothing addresses a live receiver.
struct ClaimPort {
 Probe receiver;
 bool active=false;
 uint32_t old_receipt=0;
 ClaimPort(){
  receiver.state.node_states={{"r",0,true},{"next",2,false}};
  receiver.state.edge_states={{false}};
  send(receiver,{"sandbox",3,{{"r",0,true}},{}},ACCEPT);
  old_receipt=receiver.state.order_update_id;
 }
 bool prior_overlap() const{
  return std::any_of(receiver.state.node_states.begin(),receiver.state.node_states.end(),
         [](auto const& n){return n.released && n.node_id=="next";});
 }
 bool acquire(){
  if(prior_overlap())return false;
  active=true;
  return true;
 }
 bool update(bool overlap){
  const types::Order o={"sandbox",4,{{"r",0,true},{overlap?"next":"alt",2,true}},{{true}}};
  assert(validator(&receiver,o)==ACCEPT);
  if(active && overlap)return false;
  apply_order_update(receiver.state,o);
  return true;
 }
 void clear(){assert(active);active=false;}
};

void serve(){
 ClaimPort port;
 std::string cmd;
 while(std::cin>>cmd){
  if(cmd=="grant") std::cout<<port.acquire()<<' '<<port.old_receipt<<' '<<port.receiver.state.order_update_id<<std::endl;
  else if(cmd=="overlap" || cmd=="disjoint") std::cout<<port.update(cmd=="overlap")<<' '<<port.receiver.state.order_update_id<<std::endl;
  else if(cmd=="release") {port.clear(); std::cout<<1<<std::endl;}
  else if(cmd=="read") std::cout<<port.active<<' '<<port.prior_overlap()<<' '<<port.old_receipt<<' '<<port.receiver.state.order_update_id<<std::endl;
  else assert(false);
 }
}
int main(int argc,char**){
 if(argc>1){serve();return 0;}
 // Scope is closed for the earlier update; the distinct successor is what
 // invalidates reliance on its receipt. Program order here is event order.
 for(bool overlap:{false,true}){
  ClaimPort early; assert(early.update(overlap));
  assert(early.acquire()==!overlap);
  ClaimPort late; assert(late.acquire());
  assert(late.update(overlap)==!overlap);
  late.clear();
  if(overlap)assert(late.update(true));
  assert(early.old_receipt==late.old_receipt && late.old_receipt==3);
  assert(late.receiver.state.order_update_id==4);
 }
 ClaimPort snapshot;
 assert(!snapshot.prior_overlap());
 assert(snapshot.update(true));
 assert(snapshot.prior_overlap());
 std::cout<<"native receiver: a lawful newer extension replenishes the overlap after the old receipt\n";
 std::cout<<"receiver-side claim blocks overlapping acceptance but not disjoint acceptance in the authored port\n";
}
