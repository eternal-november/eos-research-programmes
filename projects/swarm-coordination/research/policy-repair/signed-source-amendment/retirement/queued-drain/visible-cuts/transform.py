from pathlib import Path
p=Path('source/plant.cpp').read_text()
def put(a,b):
    global p
    assert p.count(a)==1
    p=p.replace(a,b)
put('bool held=false,spent=false;','bool held=false,spent=false,gated=false;')
put('if(c=="capture"){','if(c=="gate"){\n      int on;assert(stage==0 && std::cin>>on);gated=on;std::cout<<"set"<<std::endl;\n    }else if(c=="capture"){')
put('assert(stage==2 || stage==3);','assert(stage>=1);')
put('assert(stage>=2 && attempts==0 && !spent);','assert(stage>=1 && attempts==0 && !spent);\n      if(gated && stage==2){std::cout<<"hidden"<<std::endl;continue;}')
put('assert(stage>=2 && ++attempts==1);','assert(stage>=1);')
put('int j;assert(std::cin>>j && j>=0&&j<2);float side=j?-1:1;', '''int j;assert(std::cin>>j && j>=0&&j<2);
      if(gated && stage==2){std::cout<<"hidden"<<std::endl;continue;}
      assert(++attempts==1);float side=j?-1:1;''')
Path('build_input.cpp').write_text(p)
