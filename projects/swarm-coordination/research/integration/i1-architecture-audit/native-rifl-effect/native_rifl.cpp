#include <map>
#include <mutex>
#include <cassert>
#include <cinttypes>
#include <cstddef>
#include <iostream>
#define LOG(...) do {} while(0)
struct Log{ struct Reference{uint64_t p; Reference(uint64_t x):p(x){} }; };
struct AbstractLog{struct ReferenceFreer{
  unsigned called=0;uint64_t value=0;
  void freeLogEntry(Log::Reference r){called++;value=r.p;}
};};
#define HERE 0
namespace WireFormat {struct ClientLease {uint64_t leaseId,leaseExpiration;};}
struct Lease { bool validate(WireFormat::ClientLease,WireFormat::ClientLease*) {return true;} };
struct StaleRpcException{StaleRpcException(int){}};
struct ExpiredLeaseException{ExpiredLeaseException(int){}};
struct ClusterTime{uint64_t a;ClusterTime(uint64_t x=0):a(x){}
 uint64_t getEncoded()const{return a;}
 bool operator<(const ClusterTime& o)const{return a<o.a;}};
using Lock=std::unique_lock<std::mutex>;
struct UnackedRpcResults{
 struct UnackedRpc{uint64_t id;void* result;UnackedRpc(uint64_t i=0,void* p=nullptr):id(i),result(p){}};
 struct Client {
   uint64_t maxRpcId=0; int numRpcsInProgress=0; ClusterTime leaseExpiration;
   int len=2;uint64_t maxAckId=0;UnackedRpc* rpcs=new UnackedRpc[2];
   ~Client(){delete[] rpcs;}
   bool hasRecord(uint64_t);
   void* result(uint64_t);
   void recordNewRpc(uint64_t);
   void processAck(uint64_t,AbstractLog::ReferenceFreer*);
   void updateResult(uint64_t,void*);
   void resizeRpcs(int);
 };
 std::mutex mutex;
 Lease l;Lease* leaseValidator=&l;
 AbstractLog::ReferenceFreer f;AbstractLog::ReferenceFreer* freer=&f;
 std::map<uint64_t,Client> records;
 Client* getOrInitClientRecord(uint64_t k,Lock&){return &records[k];}
 Client* getClientRecord(uint64_t k,Lock&){auto it=records.find(k);return it==records.end()?nullptr:&it->second;}
 bool checkDuplicate(WireFormat::ClientLease,uint64_t,uint64_t,void**);
 void recordCompletion(uint64_t,uint64_t,void*,bool);
 void recoverRecord(uint64_t,uint64_t,uint64_t,void*);
};
#include "client.inc"
#include "top.inc"

int main(){
 UnackedRpcResults index;
 std::map<std::pair<uint64_t,uint64_t>,std::string> certified;
 std::string op;
 uint64_t client=0,rpc=0;
 while(std::cin>>op>>client>>rpc){
   auto key=std::make_pair(client,rpc);
   if(op=="frees"){uint64_t unused;std::cin>>unused;std::cout<<index.f.called<<std::endl;continue;}
   if(op=="recover"||op=="finish"){
     std::string receipt;std::cin>>receipt;
     assert(receipt.size()==12);
     auto row=certified.emplace(key,receipt);
     assert(row.first->second==receipt);
     auto ptr=&row.first->second;
     if(op=="recover")index.recoverRecord(client,rpc,0,ptr);
     else index.recordCompletion(client,rpc,ptr,false);
     std::cout<<"ok"<<std::endl;
   }else if(op=="lookup"){
     uint64_t ack;std::cin>>ack;
     WireFormat::ClientLease lease{client,77};
     void* p=nullptr;
     try{
       bool dup=index.checkDuplicate(lease,rpc,ack,&p);
       if(!dup)std::cout<<"fresh"<<std::endl;
       else if(!p)std::cout<<"pending"<<std::endl;
       else std::cout<<*static_cast<std::string*>(p)<<std::endl;
     }catch(const StaleRpcException&){std::cout<<"stale"<<std::endl;}
   }else assert(false);
 }
}
