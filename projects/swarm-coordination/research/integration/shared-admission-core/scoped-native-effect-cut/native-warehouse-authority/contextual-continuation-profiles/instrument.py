from pathlib import Path

# Expose only the existing radio guard before any first charged attempt.
p=Path("journal_effect.cc");s=p.read_text()
needle='  auto physical=[&](std::size_t k){'
assert s.count(needle)==1
s=s.replace(needle,'  std::cout<<"N "<<(int(radio(0))+2*int(radio(1)))<<std::endl;\n'+needle)
p.write_text(s)
p=Path("journal_effect.py");s=p.read_text().replace('range(4),range(4),range(2),range(4)','range(4),range(2),range(2),range(4)')
a='''                result=None
                emit(0,after,arm,edge)'''
b='''                result=None; chosen=-1; radio_mask=None
                native_grants=None
                emit(0,after,arm,edge)'''
assert s.count(a)==1
s=s.replace(a,b)
a='''                        emit(1)
                    elif line[0]=="I":'''
b='''                        native_grants=j.current(db)
                        emit(1)
                    elif line[0]=="N":
                        assert radio_mask is None
                        radio_mask=int(line[1])
                    elif line[0]=="I":'''
assert s.count(a)==1
s=s.replace(a,b)
a='''                        status,result=j.apply(db,plant,j.OLD,k)'''
b='''                        assert chosen<0
                        chosen=k
                        status,result=j.apply(db,plant,j.OLD,k)'''
assert s.count(a)==1
s=s.replace(a,b)
a='''                db.close()
            p.stdin.close();assert p.wait()==0'''
b='''                assert radio_mask==sum(1<<i for i in rad)
                assert native_grants==owner and chosen==k
                motion_mask=sum(1<<i for i in (0,1) if not pre.grid[0,i+1,2])
                print(json.dumps(dict(case=case,radio=radio_mask,motion=motion_mask,grant=native_grants,
                    settled=bool(existing),pre=plant.snapshot(pre),old=existing,chosen=chosen,
                    actual=outcome,q_tx=tx,tick_change=plant.native(db)._cur_steps-old_tick,
                    result=result,side=side),sort_keys=True))
                db.close()
            p.stdin.close();assert p.wait()==0'''
assert s.count(a)==1
s=s.replace(a,b)
# Keep only native rows on this adapter's stdout.
line=next(l for l in s.splitlines() if 'print(json.dumps({"cases":' in l)
a=s.index(line);b=s.index('if __name__',a)
s=s[:a]+s[b:]
p.write_text(s)
