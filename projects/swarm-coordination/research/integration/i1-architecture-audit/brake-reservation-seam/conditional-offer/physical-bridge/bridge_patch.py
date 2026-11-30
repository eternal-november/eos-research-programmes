from pathlib import Path
import subprocess,sys
subprocess.run([sys.executable,'patch.py'],check=True)
p=Path('plant.cpp');s=p.read_text()
s=s.replace('assert(argc==7);','assert(argc==8);',1)
anchor='      const auto now=current();'
assert s.count(anchor)==1
s=s.replace(anchor,'''      const std::string advance(argv[7]);
      assert(advance=="bridge"||advance=="idle-control");
      assert(event=="quiet"&&cut==1632&&(before==10||before==11)&&after==before);
      const float begin_x=current_measurement.position[0],begin_y=current_measurement.position[1];
      const auto vv=current_measurement.velocity;
      int high=vv[0]>=vv[1]?0:1;
      int other=1-high;
      constexpr int steps=48;
      const float dt=steps*STEP;
      V specified={0,0};
      if(advance=="bridge")specified[high]=1;
      for(int elapsed=0;elapsed<steps;elapsed++){
        assert(t+elapsed<HZ);
        p.apply(specified,false);
      }
      t+=steps;
      const auto end_bridge=p.qualify(true,grant);
      const V start_pos{begin_x,begin_y};
      for(int k=0;k<2;k++){
        assert(std::abs(end_bridge.velocity[k]-(vv[k]-specified[k]*dt))<1e-5f);
        assert(std::abs(end_bridge.position[k]-(start_pos[k]+vv[k]*dt-specified[k]*dt*dt/2))<1e-5f);
      }
      std::cout<<"progress "<<t<<" "<<(vv[high]-end_bridge.velocity[high])<<" "
               <<(vv[other]-end_bridge.velocity[other])<<std::endl;
''' + anchor)
p.write_text(s)
