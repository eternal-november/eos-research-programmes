#define main predecessor_main
#include "upstream_replay.cpp"
#undef main
int main(int argc,char** argv){
 assert(argc==3);
 const unsigned stamp=std::stoul(argv[1]), cut=std::stoul(argv[2]);
 assert((stamp==7||stamp==8)&&(cut==24||cut==25));
 World w(2);
 assert(w.send("P","Base",1,stamp/16.0));
 unsigned kept=0;
 for(const auto& [t,n]:w.state("Base").bytes_received)
   if(cut/16.0-t<=1.)kept+=n;
 // This is a proposed harmless admission check from the native
 // ledger, before consuming the actual maintenance effect below.
 const bool allowed=kept+2<=2;
 const bool actual=w.send("Q","Base",2,cut/16.0);
 assert(allowed==actual);
 std::cout<<kept<<" "<<actual<<"\n";
}
