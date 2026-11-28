from pathlib import Path
p=Path("journal_effect.cc")
s=p.read_text()
a='  for(unsigned i=0;i<nodes.size();++i)w.state(nodes[i])=snap[i];\n  assert(first_tx'
assert s.count(a)==1
b='''  auto time=[&](int j){return t+(j==0?0.:j==1?1.:17./16.);};
  auto diagnostic=[&](int j,int ri){
    const double at=time(j);
    const auto& x=nodes[1];const auto& y=peer[ri];
    unsigned tx0=live(w.state(x).bytes_sent,at);
    unsigned rx0=live(w.state(y).bytes_received,at);
    received=0;
    now=at;
    w.b.incomingMsgs.push_back({x,y,"pppp"});
    w.b.DispatchMessages();
    assert(w.b.incomingMsgs.empty() && received<=1);
    unsigned tx1=live(w.state(x).bytes_sent,at);
    assert(tx1>=tx0 && (tx1-tx0==0||tx1-tx0==4));
    std::cout<<" "<<tx0<<" "<<rx0<<" "<<(tx1-tx0)<<" "<<received;
  };
  for(int j1:{0,1,2})for(int j2:{0,1,2})if(j1<=j2)
  for(int r1:{0,1,2})for(int r2:{0,1,2}){
   for(unsigned i=0;i<nodes.size();++i)w.state(nodes[i])=snap[i];
   std::cout<<"U "<<j1<<" "<<j2<<" "<<r1<<" "<<r2;
   diagnostic(j1,r1);
   diagnostic(j2,r2);
   std::cout<<std::endl;
  }
'''
p.write_text(s.replace(a,b+a))

p=Path("journal_effect.py")
s=p.read_text()
s=s.replace('probes=[]','probes=[]; sequential=[]')
s=s.replace('                    elif line[0]=="K":','''                    elif line[0]=="U":
                        sequential.append(tuple(map(int,line[1:])))
                    elif line[0]=="K":''')
s=s.replace('probes=probes),','probes=probes,sequential=sequential),')
p.write_text(s)
