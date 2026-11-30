"""Join actual native queued datagrams to a fixture-owned effect identity."""
from pathlib import Path
def change(path,fn):
    p=Path(path);p.write_text(fn(p.read_text()))
def one(s,old,new):
    assert s.count(old)==1,old
    return s.replace(old,new)
def entry(s):
    s='''#include <cassert>
#include <deque>
#include <vector>
#include <tuple>
#include <set>
#include <string>
#include <map>
static std::deque<std::string> owned_queue;
static std::set<std::string> admitted_ids,closed_ids,retired_ids;
static std::map<std::string,unsigned> named_total;
static std::string active_id;
static std::vector<std::tuple<std::string,double,unsigned>> debits;
''' + s
    old=' while(std::cin>>t>>src>>dst>>encoded>>lost){'
    s=one(s,old,''' std::string command;
 while(std::cin>>command){
   if(command=="inspect"){
     const auto &b=f.w.state("A");
     std::cout<<"physical "<<b.bytes_sent_this_epoch<<" "<<b.bytes_sent.size();
     for(const auto &r:b.bytes_sent)std::cout<<" "<<r.first<<" "<<r.second;
     std::cout<<std::endl;continue;
   }
   if(command=="close"){
     std::string id;std::cin>>id;
     closed_ids.insert(id);std::cout<<"closed "<<id<<std::endl;continue;
   }
   if(command=="total" || command=="archive" || command=="ack"){
     std::string id;std::cin>>id;
     // Commit evidence is only consumed after drained or excluded, never
     // from raw absence in a still-submittable owner scope.
     if(retired_ids.count(id)){std::cout<<"retired"<<std::endl;continue;}
     if(!closed_ids.count(id) || std::find(owned_queue.begin(),owned_queue.end(),id)!=owned_queue.end()){
       std::cout<<"unqualified"<<std::endl;continue;
     }
     if(command=="ack"){
       // Fixture's trusted bank sends this only after its own durable save.
       retired_ids.insert(id);named_total.erase(id);
       debits.erase(std::remove_if(debits.begin(),debits.end(),
                  [&](const auto &e){return std::get<0>(e)==id;}),debits.end());
       std::cout<<"retired"<<std::endl;
     }else if(command=="total"){
       std::cout<<"total "<<id<<" "<<named_total[id]<<std::endl;
     }else{
       std::cout<<"archive "<<debits.size();
       for(const auto &[k,t,x]:debits)std::cout<<" "<<k<<" "<<t<<" "<<x;
       std::cout<<std::endl;
     }
     continue;
   }
   if(command=="drain"){
     double now;std::cin>>now;assert(now>last);last=now;
     std::vector<Frame::Marker> q;
     for(const auto &it:*f.w.b.team)q.push_back({it.first,{{it.first=="A"?2000:0}}});
     f.frame(now,q);f.w.b.DispatchMessages();
     assert(f.w.b.incomingMsgs.empty()&&owned_queue.empty());
     std::cout<<"drained"<<std::endl;continue;
   }
   std::string id="other";bool queued=command=="queue";
   if(queued)std::cin>>id>>command;
   t=std::stod(command);std::cin>>src>>dst>>encoded>>lost;''')
    return one(s,'   f.w.b.OnMessage({src,dst,payload});f.w.b.DispatchMessages();',
    '''   if(queued){
       assert(id=="old"||id=="survey");
       if (closed_ids.count(id) || !admitted_ids.insert(id).second){
         std::cout<<"refused"<<std::endl;continue;
       }
     }
     const auto sz=f.w.b.incomingMsgs.size();
     f.w.b.OnMessage({src,dst,payload});
     assert(f.w.b.incomingMsgs.size()==sz+1);
     owned_queue.push_back(id);
     assert(owned_queue.size()==f.w.b.incomingMsgs.size());
     if(queued){std::cout<<"queued"<<std::endl;continue;}
     f.w.b.DispatchMessages();assert(owned_queue.empty());''')

def dispatch(s):
    s=one(s,'    this->incomingMsgs.pop_front();','''    this->incomingMsgs.pop_front();
    assert(!owned_queue.empty());
    const std::string key=owned_queue.front();owned_queue.pop_front();''')
    s=one(s,'        std::tie(sendPacket, rssi, usingBreadcrumbs) =',
          '        active_id=key;\n        std::tie(sendPacket, rssi, usingBreadcrumbs) =')
    return one(s,'                                 msg.data().size());',
                 '                                 msg.data().size());\n        active_id.clear();')

def radio(s):
    return one(s,'  tx_state.bytes_sent_this_epoch += num_bytes;',
                '''  tx_state.bytes_sent_this_epoch += num_bytes;
  assert(!active_id.empty());
  debits.emplace_back(active_id,now,num_bytes);named_total[active_id]+=num_bytes;''')

change("native.cpp",entry)
change("radio/dispatch.inc",dispatch)
change("radio/radio.inc",radio)
