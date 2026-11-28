from pathlib import Path
import adapt_clock

# Extract the same native-fixture decision independently of the transport
# adapters. Move the reference coordinate from tick 2 to rest=0.
exact=Path("sample_source.cpp").read_text()
exact=exact[exact.index("using Pair="):exact.index("struct Answer")]
a='constexpr int first=32,last=48,earliest=24,deadline=72,arm=8;'
b='constexpr int first=16,last=32,earliest=8,deadline=56,arm=0;'
assert exact.count(a)==1
Path("sample.inc").write_text(exact.replace(a,b))

p=Path("mission.cpp");s=p.read_text()
a=s.index(" assert(argc==9);")
b=s.index(" const int world",a)
s=s[:a]+''' assert(argc==12);Scene s(argv[1]);
 const int policy=std::stoi(argv[5]);
 const int encoding=std::stoi(argv[6]); // 4 or 1 eighth-ticks per count
 const bool align=std::stoi(argv[7]);
 const int offA=std::stoi(argv[8]),offB=std::stoi(argv[9]);
 const int phaseA=std::stoi(argv[10]),phaseB=std::stoi(argv[11]);
 assert((encoding==1||encoding==4)&&policy>=0&&policy<=2);
 assert(0<=phaseA&&phaseA<4&&0<=phaseB&&phaseB<4);
 assert(!align||(phaseA==0&&phaseB==0));
'''+s[b:]
s=s.replace('#include "timer.inc"','#include "sample.inc"')
a=s.index(' struct Clock {')
b=s.index(' const auto normal_pose=',a)
s=s[:a]+''' // The modeled commissioning and execution share this actual
 // phase contract and receiver decoder version. The solver cannot
 // consult either individual phase or its actual offset.
 std::vector<int> possible=Timed::solve(4,2,align,encoding,policy!=1);
 if(policy==1)assert(possible==Timed::solve(4,2,align,encoding,true));
 const int target=policy==2?20:possible.empty()?-1:possible.front();
 const Timed::Pair offset{offA,offB}, samplerPhase{phaseA,phaseB};
'''+s[b:]
s=s.replace('const auto msg=std::string(1,char(target));','assert(target%encoding==0);\n     const auto msg=std::string(1,char(target/encoding));')
s=s.replace('localTarget[i]=int(got[0]);','localTarget[i]=int(got[0])*encoding;')
s=s.replace('rest+15625*q','rest+q*15625/8') # metadata only; actual physical RF cut below keeps exact scale
s=s.replace('commissioned[i]->at(q)>=localTarget[i]','q%4==samplerPhase[i]&&q+offset[i]>=localTarget[i]')
s=s.replace('const auto x=secs(at);','const auto x=secs(rest)+q/512.;')
s=s.replace('rest+15625*Timed::deadline','rest+15625*Timed::deadline/8')
s=s.replace('Timed::applied({{0,0},{offA,offB}},target)','Timed::direct(offset,samplerPhase,4,target)')
s=s.replace('assert(!aux1.empty()==(target<0||offA==offB));','assert(!aux1.empty()==Timed::protectedOld({activated[0],activated[1]}));')
s=s.replace('t=rest+Timed::deadline*15625;','t=rest+Timed::deadline*15625/8;')
p.write_text(s)

p=Path("bridge.py");s=p.read_text()
a=s.index('            policy,common,x,y=win')
b=s.index('            assert max(b for ',a)
s=s[:a]+'''            policy,codec,align,x,y,a,b=win
            want=20 if policy==2 else -1 if not align and codec==4 else 20 if codec==4 else 19
            assert target==want
            if target<0:assert actA==actB==-1
            else:
                assert actA==(target-x)+(a-(target-x))%4
                assert actB==(target-y)+(b-(target-y))%4
                assert 8<=min(actA,actB)<=max(actA,actB)<=56
            sample,primary,cut=read("primary",3)
            x=sample
            assert int(cut)==rest+7*15625
'''+s[b:]
a=s.index('    summary={}',s.index('def main'))
b=s.index('if __name__=="__main__":',a)
s=s[:a]+'''    summary={}
    for policy in range(3):
      names=("scope","direct","stale")
      records=[]
      for codec,align,a,b,x,y in ((4,1,0,0,6,10),(4,1,0,0,-18,-14),
                   (1,0,1,3,6,10),(1,0,0,3,-14,-18),(4,0,1,3,6,10),(4,0,0,3,-14,-18)):
         for w,gc,dc in product(range(2),("before","after"),("before","after")):
            r=trace(binary,sites,w,2,3,6,dc,'checked',"clearance",gc,0,"resource-scoped",
                     (policy,codec,align,x,y,a,b))
            assert r["effects"]==1 and r["ack"] and r["egress"]<454000000 and r["timely_effect"]
            expected=(policy!=2 or align or x<0)
            assert r["audit"]==([1,2] if expected else [2])
            records.append(r)
      summary[names[policy]]=dict(n=len(records),old=sum(1 in r["audit"] for r in records),
            actual_timers=sum(r["activated"] for r in records),egress=max(r["egress"] for r in records))
    assert summary["scope"]==summary["direct"]
    assert summary["scope"]["actual_timers"]==32 and summary["stale"]["old"]==32
    print(json.dumps(summary,sort_keys=True))
''' + s[b:]
p.write_text(s)
