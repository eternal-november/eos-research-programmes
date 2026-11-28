from pathlib import Path
p=Path('journal_effect.cc')
s=p.read_text()
a='    assert((from=="Q"&&data=="qqqq")||(from=="P"&&data=="pppp"));'
b='''    if(data=="perm"){
      assert(from=="P"&&dst=="C"&&k==2);
      std::cout<<"G"<<std::endl;
      int ok;assert(std::cin>>ok&&ok==1);
    }else assert((from=="Q"&&data=="qqqq")||(from=="P"&&data=="pppp"));'''
assert s.count(a)==1
s=s.replace(a,b)
a='  for(unsigned i=0;i<nodes.size();++i)w.state(nodes[i])=snap[i];\n  assert(first_tx'
assert s.count(a)==1
b='''  for(int order:{0,1}){
   for(unsigned i=0;i<nodes.size();++i)w.state(nodes[i])=snap[i];
   std::cout<<"B "<<order<<std::endl;
   unsigned ready;assert(std::cin>>ready&&ready==1);
   for(int phase:{0,1}){
    const bool grant=phase!=order;
    unsigned pretx=live(w.state("P").bytes_sent,t);
    unsigned prerx=live(w.state("C").bytes_received,t);
    received=0;now=t;
    w.b.incomingMsgs.push_back({"P","C",grant?"perm":"pppp"});
    w.b.DispatchMessages();
    assert(w.b.incomingMsgs.empty()&&received<=1);
    unsigned delta=live(w.state("P").bytes_sent,t)-pretx;
    assert(delta==0||delta==4);
    std::cout<<"E "<<grant<<" "<<pretx<<" "<<prerx<<" "<<delta<<" "<<received<<std::endl;
   }
   std::cout<<"L"<<std::endl;
   assert(std::cin>>ready&&ready==1);
  }
'''
s=s.replace(a,b+a)
p.write_text(s)

p=Path('motion_journal.py')
s=p.read_text()
a='def apply(db,plant,key,actor,termination=False):'
b='''def qualify_b(db):
    db.execute("begin immediate")
    current_mask=current(db)
    db.execute("update power set mask=? where singleton=1",(current_mask | 2,))
    db.execute("insert into revision values (2,?,?)",(current_mask,current_mask|2))
    db.commit()

'''+a
assert s.count(a)==1
s=s.replace(a,b)
s=s.replace('def resolved(db,key):', '''def intent(key):
    return "pending-inspection:epoch8:{B}" if key=="post-handoff-job" else LAW

def resolved(db,key):''')
assert s.count('assert row[0]==LAW')==1 and s.count('(key,LAW,tick,enc(result))')==1
s=s.replace('assert row[0]==LAW','assert row[0]==intent(key)')
s=s.replace('(key,LAW,tick,enc(result))','(key,intent(key),tick,enc(result))')
s=s.replace('        assert actor in (0,1)','        assert actor in (0,1) and (key!="post-handoff-job" or actor==1)')
p.write_text(s)

p=Path('journal_effect.py')
s=p.read_text()
a='                native_grants=None; probes=[]'
assert s.count(a)==1
s=s.replace(a,a+'; branches=[]; branch=None; emitted=False')
a='                    elif line[0]=="K":'
b='''                    elif line[0]=="B":
                        assert branch is None
                        branch=j.connect(":memory:")
                        db.backup(branch)
                        begin=j.current(branch)
                        old_before=j.resolved(branch,j.OLD)
                        physical=not bool(plant.native(branch).grid[0,2,2])
                        trace=[]; emitted=False
                        emit(1)
                    elif line[0]=="G":
                        assert branch is not None and not emitted
                        j.qualify_b(branch)
                        emitted=True
                        emit(1)
                    elif line[0]=="E":
                        assert branch is not None
                        trace.append(tuple(map(int,line[1:])))
                    elif line[0]=="L":
                        assert branch is not None
                        assert j.resolved(branch,j.OLD)==old_before
                        status,new=j.apply(branch,plant,"post-handoff-job",1)
                        branches.append(dict(begin=begin,end=j.current(branch),physical=physical,
                            response=trace,status=status,new=new,
                            prior=old_before,audit=j.resolved(branch,j.OLD),accepted=emitted,
                            newlaw=branch.execute("select law from receipt where key=?",("post-handoff-job",)).fetchone(),
                            revisions=list(branch.execute("select * from revision order by epoch"))))
                        branch.close();branch=None;emit(1)
'''+a
assert s.count(a)==1
s=s.replace(a,b).replace('probes=probes),','probes=probes,branches=branches),')
p.write_text(s)
