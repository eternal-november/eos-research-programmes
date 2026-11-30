"""Add an offer/commit seam to the pinned civil physical fixture."""
from pathlib import Path
p=Path(__file__).parent
s=(p/'parent.cpp').read_text()
def one(a,b):
    global s
    assert s.count(a)==1,a
    s=s.replace(a,b)
one('#include <iomanip>', '#include <iomanip>\n#include <fstream>')
one('explicit Physical(int order)', 'explicit Physical(int order, float level)')
one('i==order ? 1.f : 1.f/3','i==order ? level : 1.f/3')
one('const bool early_gap=std::string(argv[2])=="interleaved", grant=std::string(argv[4])=="held";',
'''const std::string kind(argv[2]);
  const float level=kind=="strong"?1.f:kind=="reduced"?31.f/32:33.f/32;
  const auto current=[&](){
    std::ifstream in(argv[4]);
    std::string permit; int epoch;
    assert(bool(in >> permit >> epoch));
    assert(permit=="flex"||permit=="early-only");
    return std::make_pair(permit,epoch);
  };
  const bool grant=true; // local actuator read, not remote calendar-change authority''')
one('const int begin=early_gap ? HZ:T-GAMMA;\n  Physical p(order);','int begin=HZ;\n  Physical p(order,level);')
one('    bool reserved=(begin<=t&&t<begin+GAMMA);',
'''    if(t==cut){
      // Produce current plant values and prospective reservation authority
      // under the original state. The current lock later recognizes a
      // separately changed calendar grant even if a proposal is already out.
      const auto sample=p.qualify(true,grant);
      const auto original=current();
      std::cout<<std::setprecision(12)<<"sample "<<sample.position[0]<<" "
               <<sample.position[1]<<" "<<sample.velocity[0]<<" "
               <<sample.velocity[1]<<" "<<original.first<<" "<<original.second<<std::endl;
      std::string reservation; assert(bool(std::cin>>reservation));
      const bool tail=(reservation=="tail");
      assert(tail||reservation=="early"||reservation=="none");
      const auto now=current();
      const bool allowed=reservation!="none" && (!tail||now.first=="flex");
      if(allowed&&tail)begin=T-GAMMA;
      std::cout<<(allowed?"reserved ":"kept-original ")<<begin<<" "<<now.second<<std::endl;
    }
    bool reserved=(begin<=t&&t<begin+GAMMA);''')
# Document source changes; do not accidentally use audit data as a controller input before the cut.
one('The control branch never gets order/early_gap;', 'The control branch never gets order/level;')
one('  V maxpos{0,0}; Reading at{};', '  V maxpos{0,0}; Reading at{}; int first_side=-1,last_side=-1,side_steps=0;')
one('    p.apply(f,reserved); const auto after=p.audit();', '''    float prior_side=p.unrelated();
    p.apply(f,reserved); const auto after=p.audit();
    if(p.unrelated()>prior_side+1e-6f){
      if(first_side<0)first_side=t;
      last_side=t+1;++side_steps;
    }''')
one('  const auto end=p.audit();', '''  const auto end=p.audit();
  std::cout<<"side-effect "<<first_side<<" "<<last_side<<" "<<side_steps<<std::endl;''')
(p/'plant.cpp').write_text(s)
