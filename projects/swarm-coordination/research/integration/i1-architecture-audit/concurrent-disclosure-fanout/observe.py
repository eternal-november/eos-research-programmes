"""Generate a reviewed fixture observer, not a native broker modification."""
from pathlib import Path
p=Path("upstream_replay.cpp");s=p.read_text()
def swap(a,b):
    global s
    assert s.count(a)==1,(a,s.count(a))
    s=s.replace(a,b,1)
swap(" void DispatchMessages();"," void DispatchMessages();\n bool Bind(const std::string &, const std::string &);")
swap(" bool Request(const std::string&,subt::msgs::Datagram msg){",
     " std::vector<std::string> successful;\n bool Request(const std::string& listener,subt::msgs::Datagram msg){")
swap("  return receiver->OnMessageRos(r,res);","  bool ok=receiver->OnMessageRos(r,res);\n  if(ok)successful.push_back(listener);\n  return ok;")
Path("observed_world.cpp").write_text(s)
