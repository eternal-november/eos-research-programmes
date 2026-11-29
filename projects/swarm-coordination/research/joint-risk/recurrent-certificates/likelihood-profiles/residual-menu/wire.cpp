#define main parent_replay
#include "staged_replay.inc"
#undef main
int main() {
 int a,b,rank,decision;
 while(std::cin>>a>>b>>rank>>decision){
    for(int cap:{6,7,9})for(int arm:{0,1,2,3})
    for(bool rA:{false,true})for(bool rB:{false,true})
    for(bool lossA:{false,true})for(bool lossB:{false,true}) {
      World w(cap);Ref d{unsigned(cap),{},{}};
      std::map<char,std::string> in;
      w.app.callbacks["Base:7"]=[&](auto s,auto,auto,auto v){
        assert((v[0]=='D'||v[0]=='A')==(s=="P"));in[v[0]]=v;
      };
      auto put=[&](std::string s,std::string v,double t,bool valid){
        now=t;w.path_available=valid;
        auto expect=d.send(s,"Base",v.size(),t,valid);
        w.b.incomingMsgs.push_back({s,"Base",v});w.b.DispatchMessages();
        assert(w.b.incomingMsgs.empty()&&in.count(v[0])==expect.second);
      };
      put("P","D423",0,true);
      std::string msg;
      if(arm==0)msg=std::string{'S',char('0'+decision)};
      if(arm==1)msg=std::string{'C',char('0'+rank)};
      if(arm==2){
        int symbol=65*a+b;
        msg=std::string{'F',char(symbol/256),char(symbol%256)};
      }
      if(arm==3)msg=std::string{'O',char('0'+rank)};
      put("Q",msg,.25,true);
      put("P",std::string{'A',char('0'+rA)},1.5,!lossA);
      put("Q",std::string{'B',char('0'+rB)},1.625,!lossB);
      assert(in.at('D')=="D423");
      auto m=in.count(msg[0])!=0;
      auto r=in.count('A')?(in['A'][1]=='1'?'A':'a'):'x';
      auto s=in.count('B')?(in['B'][1]=='1'?'B':'b'):'y';
      // Output binary payload as integer data, not a synthetic delivered code.
      int low=m?static_cast<unsigned char>(in[msg[0]][1]):-1;
      int high=m&&arm==2?static_cast<unsigned char>(in[msg[0]][2]):-1;
      std::cout<<a<<' '<<b<<' '<<rank<<' '<<decision<<' '<<cap<<' '<<arm<<' '
           <<r<<s<<' '<<low<<' '<<high<<' '<<in['D']<<'\n';
    }
 }
}
