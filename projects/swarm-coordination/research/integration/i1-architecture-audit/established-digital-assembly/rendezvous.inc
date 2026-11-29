#include <iostream>
#include <string>
int main() {
  UnackedRpcResults r;
  std::string cmd;unsigned lane,id,ack;uint64_t value;
  while(std::cin>>cmd){
     if(cmd=="request"){
       assert(bool(std::cin>>lane>>id>>ack));
       const bool cached=r.request(lane,id,ack,value);
       std::cout<<cached<<" "<<value<<std::endl;
     } else if(cmd=="finish") {
       assert(bool(std::cin>>lane>>id>>value));
       r.finish(lane,id,value);std::cout<<"ok"<<std::endl;
     } else assert(false);
  }
}
