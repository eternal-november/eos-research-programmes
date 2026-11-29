#define main parent_replay
#include "staged_replay.inc"
#undef main

int main() {
 for(int a:{-1,0,1})for(int b:{-1,0,1})for(int c:{-1,0,1})
 for(int cap:{6,9,12})for(bool split:{false,true})for(bool wide:{false,true})
 for(bool spread:{false,true})for(bool contradiction:{false,true}) {
   World w(cap);Ref ref{unsigned(cap),{},{}};
   std::map<char,std::string> arrived;
   w.app.callbacks["Base:7"]=[&](auto tx,auto,auto,auto payload){
       assert((tx=="Q")== (payload[0]=='D'));
       arrived[payload[0]]=payload;
   };
   auto send=[&](std::string src,std::string payload,double cut,bool good){
       now=cut;w.path_available=good;
       w.b.incomingMsgs.push_back({src,"Base",payload});
       auto expected=ref.send(src,"Base",payload.size(),cut,good);
       w.b.DispatchMessages();assert(w.b.incomingMsgs.empty());
       assert(arrived.count(payload[0])==expected.second);
   };
   auto packet=[](char kind,int low,int high){
       return std::string{kind,char('4'+low),char('4'+high)};
   };
   // Same capture cut for each named pair, independent of the choice of
   // which later message arrives. Widening is an explicit export bound.
   int ab=(10+b)-(10+a),bc=(20+c)-(20+b);
   send("P",packet('A',ab,ab),0,true);
   send("Q","D42",.25,true);
   send("P",packet('B',bc-(wide?1:0),bc+(wide?1:0)),spread?1.125:.75,!split);
   if(contradiction && !wide && arrived.count('B'))
       send("P",packet('X',c-a+1,c-a+1),spread?1.25:.875,true);
   auto show=[&](char x){return arrived.count(x)?arrived[x]:"-";};
   std::cout<<a<<' '<<b<<' '<<c<<' '<<cap<<' '<<split<<' '<<wide<<' '
     <<spread<<' '<<contradiction<<' '<<2+c<<' '
     <<show('A')<<' '<<show('B')<<' '<<show('X')<<' '<<show('D')<<'\n';
 }
}
