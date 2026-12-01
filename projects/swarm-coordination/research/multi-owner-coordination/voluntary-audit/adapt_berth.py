from pathlib import Path
p=Path(__file__).resolve().parent/"source"
s=(p/"berth.pinned.cpp").read_text()
needle="    }else if(a=='c'||a=='d'){"
assert s.count(needle)==1
addition="""    }else if(a=='v'){
      std::cout<<"read "<<int(gate->GetPosition().y>.99f)<<std::endl;
    }else if(a=='q'){
      if(opened){
        gate->SetLinearVelocity({0,-32});steps(32);gate->SetLinearVelocity({0,0});
        assert(std::abs(gate->GetPosition().y)<1e-6f);
      }
      opened=false;std::cout<<"closed"<<std::endl;
"""
(p/"berth.cpp").write_text(s.replace(needle,addition+needle))
