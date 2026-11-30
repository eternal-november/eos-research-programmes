"""Instrument only actual mutation points inside exact benign broker methods."""
from pathlib import Path as P
src=P("src1").read_text()
lead=src[:src.index("*/")+2]+"\n"
def cut(tag):
    i=src.index(tag);return src[i:src.index("\n}",i)+2]+"\n"
def sub(s,key,new):
    assert s.count(key)==1,key
    return s.replace(key,new)

b=cut("bool Broker::Bind(")
b=sub(b,"    for (const auto &client : clientsV)\n    {","    for (const auto &client : clientsV)\n    {\n      ++client_scans;")
b=sub(b,"  this->endpoints[_endpoint].push_back(clientInfo);","  this->endpoints[_endpoint].push_back(clientInfo);\n  touches.push_back({\"add\",_endpoint,_clientAddress});\n  if(indexed){ const auto inserted=inverse[_clientAddress].insert(_endpoint).second; assert(inserted); ++index_writes;++index_size;++index_cells; }")

r=cut("bool Broker::Register(")
r=sub(r,"    (*this->team)[_id] = newMember;","    (*this->team)[_id] = newMember;\n    touches.push_back({\"birth\",\"-\",_id});")

u=cut("bool Broker::Unregister(")
u=sub(u,"  this->team->erase(_id);","  this->team->erase(_id);\n  touches.push_back({\"retire\",\"-\",_id});")
u=sub(u,"    auto &clientsV = endpointKv.second;","    ++row_scans;\n    auto &clientsV = endpointKv.second;")
u=sub(u,"      if (i->address == _id)\n        i = clientsV.erase(i);","      ++client_scans;\n      if (i->address == _id) {\n        touches.push_back({\"remove\",endpointKv.first,_id});\n        i = clientsV.erase(i);\n      }")

x=cut("void Broker::Reset()")
x=sub(x,"  this->incomingMsgs.clear();","  wiped_rows=this->endpoints.size();\n  wiped_queue=this->incomingMsgs.size();\n  touches.push_back({\"reset\",\"-\",\"-\"});\n  this->incomingMsgs.clear();")
u_fast=sub(u,"bool Broker::Unregister(", "bool Broker::UnregisterIndexed(")
u_fast=sub(u_fast,"  for (auto &endpointKv : this->endpoints)\n  {\n    ++row_scans;\n    auto &clientsV = endpointKv.second;",
"""  auto rows=inverse.find(_id);
  const std::set<std::string> empty;
  const auto &keys=(rows==inverse.end()?empty:rows->second);
  for (const auto &key : keys)
  {
    ++row_scans;
    auto &clientsV = this->endpoints.at(key);""")
u_fast=sub(u_fast,'{"remove",endpointKv.first,_id}','{"remove",key,_id}')
u_fast=sub(u_fast,"  return true;","  if(rows!=inverse.end()) { ++index_writes; index_size-=rows->second.size(); index_cells+=rows->second.size(); inverse.erase(rows); }\n  return true;")
x=sub(x,"  this->endpoints.clear();","  this->endpoints.clear();\n  if(indexed){index_writes+=inverse.size(); index_cells+=index_size; index_size=0; inverse.clear();}")
P("lifecycle.inc").write_text(lead+b+r+u+u_fast+x)
p=P("replay.cpp");s=p.read_text()
s=sub(s,"struct TeamNode {\n std::string name;","struct TeamNode {\n std::string name,address;")
s=sub(s,"struct BrokerClientInfo{","using TeamMember=TeamNode;\nstruct BrokerClientInfo{")
s=sub(s," void DispatchMessages();"," void DispatchMessages();\n void Reset();\n bool Register(const std::string&);\n bool UnregisterIndexed(const std::string&);\n std::map<std::string,std::set<std::string>> inverse;\n bool indexed=false;\n radio_configuration default_radio_configuration;")
s=sub(s," bool Request(const std::string&,subt::msgs::Datagram msg){"," bool Request(const std::string& address,subt::msgs::Datagram msg){\n  delivery_address=address;")
p.write_text(s)
