"""Bind a checked contingent offer at an actual, qualified consuming cut."""
from pathlib import Path
import subprocess,sys
p=Path(__file__).parent
subprocess.run([sys.executable,str(p/'parent_patch.py')],check=True)
s=(p/'plant.cpp').read_text()
def one(a,b):
    global s
    assert s.count(a)==1,a
    s=s.replace(a,b)
one('  float unrelated() const', '''  void incoming(int i,float delta){lane[i]->ApplyLinearImpulseToCenter({delta,0},true);}
  float unrelated() const''')
one(' assert(argc==6);',' assert(argc==7);')
one('assert(permit=="flex"||permit=="early-only");','assert(permit=="flex"||permit=="early-only"||permit=="tail-only"||permit=="mid-only");')
a=s.index('      std::string reservation; assert(bool(std::cin>>reservation));')
b=s.index('\n    }\n    bool reserved',a)
s=s[:a]+'''      std::string offer; assert(bool(std::cin>>offer));
      const std::string event(argv[6]);
      assert(event=="quiet"||event=="small"||event=="large");
      if(event!="quiet")p.incoming(order,event=="small"?1.f/8192:1.f/16);
      const auto current_measurement=p.qualify(true,grant);
      // Match the prior and new actual state to the same proved box. This
      // code never reads the scenario's level or named fast lane to qualify.
      const auto classify=[&](Reading read){
        constexpr float epsilon=.000199f;
        const float d=float(cut)*STEP;
        for(int lane_index=0;lane_index<2;lane_index++){
          for(float hi:{1.f,31.f/32}){
            const V start{lane_index==0?hi:1.f/3,lane_index==1?hi:1.f/3};
            bool good=true;
            for(int i=0;i<2;i++){
              good &= std::abs(read.position[i]-(start[i]*d-d*d/4))<=epsilon;
              good &= std::abs(read.velocity[i]-(start[i]-d/2))<=epsilon;
            }
            if(good)return hi==1.f?10+lane_index:20+lane_index;
          }
        }
        return -1;
      };
      const int before=classify(sample), after=classify(current_measurement);
      const auto now=current();
      std::array<std::string,3> options{"","",""};
      if(offer=="early")options[0]="early";
      else if(offer=="mid+tail")options={"mid","tail",""};
      else if(offer=="early+mid+tail")options={"early","mid","tail"};
      else if(offer=="mid"||offer=="tail")options[0]=offer;
      else assert(offer=="none");
      std::string selected="none";
      if(before>=0 && before==after){
        for(const auto &x:options)
          if(!x.empty()&&(now.first=="flex"||now.first==x+"-only")){selected=x;break;}
      }
      // Previous original service stays owed and has its own grandfathered
      // reservation. A ban on NEW issue in that slot does not erase it.
      const std::string enacted=selected!="none"?selected:"early";
      if(enacted=="tail")begin=T-GAMMA;
      if(enacted=="mid")begin=5*HZ/4;
      std::cout<<"bound "<<selected<<" "<<enacted<<" "<<begin<<" "<<now.second
               <<" "<<(before>=0&&before==after)<<std::endl;
''' + s[b:]
(p/'plant.cpp').write_text(s)
