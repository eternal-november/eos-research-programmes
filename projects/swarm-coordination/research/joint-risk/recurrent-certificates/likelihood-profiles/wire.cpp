#define main base
#include "staged_replay.inc"
#undef main
int main() {
 for(int raw=0;raw<16;++raw)for(int cap:{5,6,9})for(int arm:{0,1,2,3})
 for(bool second_lost:{false,true})for(bool export_lost:{false,true}){
  World w(cap);Ref ref{unsigned(cap),{},{}};
  auto lab=std::make_shared<TeamNode>(*w.b.team->at("Base"));
  lab->name="Lab";w.b.team->emplace("Lab",lab);
  w.b.endpoints["Lab:7"].push_back({"Lab"});
  std::map<char,std::string> observed;
  std::string atGate,old;
  w.app.callbacks["Lab:7"]=[&](auto s,auto,auto,auto v){assert(s=="P");observed[v[0]]=v;};
  w.app.callbacks["Base:7"]=[&](auto s,auto,auto,auto v){
    if(v[0]=='D'){assert(s=="P");old=v;}else{assert(s=="Q");atGate=v;}
  };
  auto send=[&](std::string s,std::string d,std::string v,double t,bool ok){
    now=t;w.path_available=ok;
    auto want=ref.send(s,d,v.size(),t,ok);
    w.b.incomingMsgs.push_back({s,d,v});w.b.DispatchMessages();
    assert(w.b.incomingMsgs.empty());
    bool got=d=="Lab"?observed.count(v[0]):(v[0]=='D'?old==v:atGate==v);
    assert(got==want.second);
  };
  for(int i=0;i<4;++i)send("P","Lab",std::string{char('a'+i),char('0'+((raw>>i)&1))},
                 double(i/2)*1.5+double(i%2)*.125, !(i==3&&second_lost));
  int na=0,nb=0,a=0,b=0;std::string history="R";
  for(int i=0;i<4;++i){
   auto it=observed.find(char('a'+i));
   if(it==observed.end()){history+='-';continue;}
   char x=it->second[1];history+=x;
   if(i<2){++na;a+=x-'0';}else{++nb;b+=x-'0';}
  }
  // The by-design type counts are public only in arm 0/1, where a locally
  // delivered qualification receipt accompanies the decision window.
  // The mask-aware arm can encode a missing outcome without treating it
  // as a negative observation. All deterministic format indices fit bytes.
  std::string payload;
  if(arm==0&&na==2&&nb==2)payload=std::string{'C',char('0'+a*3+b)};
  if(arm==1&&na==2&&nb==2)payload=std::string{'B',char('0'+b*3+a)};
  if(arm==2)payload=history;
  if(arm==3)payload=std::string{'M',char('A'+(nb==1?9:0)+a*3+b)};
  send("P","Base","D423",3.0,true);
  if(!payload.empty())send("Q","Base",payload,3.25,!export_lost);
  assert(old=="D423");
  std::cout<<raw<<' '<<cap<<' '<<arm<<' '<<second_lost<<' '<<export_lost
      <<' '<<history<<' '<<(atGate.empty()?"-":atGate)<<' '<<old<<'\n';
 }
}
