// Read pre-dispatch receiver debit without invoking either report.
#define main prior_main
#include "upstream_replay.cpp"
#undef main

int main() {
 int admitted_before, n;
 while(std::cin>>admitted_before>>n) {
   assert(n>=1);
   World world(1);
   assert(world.send("P","Base",1,0));
   int appDeliveries=world.recv;
   if(admitted_before>=0) {
     assert(admitted_before<=10);
     assert(world.send("P","Base",1,admitted_before/8.0));
     ++appDeliveries;
   }
   // One owned serial cut after the verified pre-cut background
   // and before either tested probe. A pending ticket comes
   // from the separately owned sealed input fixture, not from a
   // claim that the unmodified broker knows future arrivals.
   const auto &debits=world.state("Base").bytes_received;
   bool dirty=false;
   for(int k=0;k<n;++k) {
   int enrolled_after;
   assert(bool(std::cin>>enrolled_after));
   int witnesses[2]={0,0};
   int index=0;
   for (int cut : {10,18}) {
     for (auto [stamp,count]:debits) {
       int ts=stamp*8;
       assert(ts<=10 && count==1);
       if(cut-ts<=8) ++witnesses[index];
     }
     if(enrolled_after>=0) {
       assert(enrolled_after>10);
       // Without an earlier probe in the later arm, this single
       // enrolled send is the only event after cut 10. Its TX/RX
       // admissibility uses the same native retained window at
       // arrival, tested below via complete independent replays.
       bool busy=false;
       for (auto [stamp,count]:debits) {
         if(enrolled_after-stamp*8<=8) busy=true;
       }
       if(!busy && enrolled_after<=cut && cut-enrolled_after<=8)
         ++witnesses[index];
     }
     assert(witnesses[index]<=1);
     ++index;
   }
   dirty=dirty||(witnesses[0]!=witnesses[1]);
   }
   assert(world.recv==appDeliveries);
   std::cout << dirty << '\n';
 }
}
