from pathlib import Path
import sys
src=(Path(__file__).resolve().parent/"parent.cc").read_text()
a="struct Header {int secs=0;"
b="""struct Header {int secs=0;
  Header* mutable_stamp(){return this;} void CopyFrom(Header x){secs=x.secs;}"""
assert src.count(a)==1
src=src.replace(a,b)
a="struct Pose {std::string n; double x; const std::string& name()const{return n;}};"
b="""struct Pose {std::string n; double x=0; uint32_t id=0;
  const std::string& name()const{return n;}
  void set_name(const std::string& v){n=v;}
  void set_id(uint32_t v){id=v;}
};"""
assert src.count(a)==1
src=src.replace(a,b)
a="struct Pose_V {Header h; std::vector<Pose> v;"
b="""struct Pose_V {Header h; std::vector<Pose> v;
  Pose* add_pose(){v.emplace_back();return &v.back();}
  Header* mutable_header(){return &h;}
"""
assert src.count(a)==1
src=src.replace(a,b)
src=src[:src.index("int main(){")]
Path(sys.argv[1]).write_text(src)
