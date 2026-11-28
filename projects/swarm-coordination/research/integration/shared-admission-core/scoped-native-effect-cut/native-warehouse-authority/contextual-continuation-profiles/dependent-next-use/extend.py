from pathlib import Path

p=Path("journal_effect.cc")
s=p.read_text()
a='  auto send=[&](const std::string& from,int k,double t){'
b='''  unsigned received=0;
  for(int k:{0,1,2}){
   auto old_callback=w.app.callbacks[peer[k]+":7"];
   w.app.callbacks[peer[k]+":7"]=[&,k,old_callback](auto from,auto dst,auto port,auto data){
    if(data=="owed"||data=="side"){old_callback(from,dst,port,data);return;}
    assert((from=="Q"&&data=="qqqq")||(from=="P"&&data=="pppppppppppp"));
    assert(dst==peer[k]);++received;
   };
  }
'''+a
assert s.count(a)==1
s=s.replace(a,b)
a='  std::cout<<"O "<<old'
pos=s.index(a)
s=s[:pos]+'''  // Every continuation starts at the identical causal prefix.
  const std::array<std::string,5> nodes={"Q","P","A","B","C"};
  std::array<rf_interface::radio_state,5> snap;
  for(unsigned i=0;i<nodes.size();++i)snap[i]=w.state(nodes[i]);
  auto live=[](const auto& xs,double at){
   unsigned n=0;for(const auto& v:xs)if(v.first>=at-1.)n+=v.second;return n;
  };
  unsigned first_tx=w.state("Q").bytes_sent_this_epoch;
  for(int j:{0,1,2})for(int si:{0,1})for(int ri:{0,1,2}){
   for(unsigned i=0;i<nodes.size();++i)w.state(nodes[i])=snap[i];
   const double at=t+(j==0?0.:j==1?1.:17./16.);
   const auto& x=nodes[si];const auto& y=peer[ri];
   unsigned tx0=live(w.state(x).bytes_sent,at);
   unsigned rx0=live(w.state(y).bytes_received,at);
   received=0;
   now=at;
   w.b.incomingMsgs.push_back({x,y,si?"pppppppppppp":"qqqq"});
   w.b.DispatchMessages();
   assert(w.b.incomingMsgs.empty() && received<=1);
   unsigned tx1=live(w.state(x).bytes_sent,at);
   assert(tx1>=tx0 && (tx1-tx0==0||tx1-tx0==unsigned(si?12:4)));
   std::cout<<"K "<<j<<" "<<si<<" "<<ri<<" "<<tx0<<" "<<rx0<<" "<<(tx1-tx0)<<" "<<received<<std::endl;
  }
  for(unsigned i=0;i<nodes.size();++i)w.state(nodes[i])=snap[i];
  assert(first_tx==w.state("Q").bytes_sent_this_epoch);
'''+s[pos:]
p.write_text(s)

p=Path("journal_effect.py")
s=p.read_text()
a='                native_grants=None'
assert s.count(a)==1
s=s.replace(a,a+'; probes=[]')
a='                    elif line[0]=="I":'
assert s.count(a)==1
s=s.replace(a,'''                    elif line[0]=="K":
                        probes.append(tuple(map(int,line[1:])))
'''+a)
a='                    result=result,side=side),sort_keys=True))'
assert s.count(a)==1
s=s.replace(a,'                    result=result,side=side,probes=probes),sort_keys=True))')
p.write_text(s)
