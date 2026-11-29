import hashlib
import re
from pathlib import Path
import sys

root=Path(__file__).resolve().parent
def pin(file,sha):
    b=(root/file).read_bytes()
    if hashlib.sha1(b"blob %d\0"%len(b)+b).hexdigest()!=sha:
        raise ValueError(f"incorrect Git blob for {file}")
    return b.decode()

plugin=pin("CommsBrokerPlugin.cc","e010ad0e8f58210137e92bdd5bf3c8866972e20e")
broker=pin("broker.cc","14bcee7b7cad714e2395bed4786236a56bba2a4a")
def literal_between(s,start,end):
    a=s.index(start)
    b=s.index(end,a)
    return s[a:b]
def broker_func(header):
    a=broker.index(header)
    m=re.search(r"^/{30,}[ \t]*$",broker[a:],re.M)
    assert m
    return broker[a:a+m.start()]

output=Path(sys.argv[1]); output.mkdir(parents=True,exist_ok=True)
(output/"setup.inc").write_text(literal_between(plugin,"  auto updatePoseFunc =","  broker.Start();"))
(output/"pose.inc").write_text(literal_between(plugin,"void CommsBrokerPlugin::OnPose(","/////////////////////////////////////////////////"))
headers=["void Broker::DispatchMessages()","bool Broker::Bind(","bool Broker::Register(","bool Broker::Unregister(","void Broker::Reset()"]
(output/"broker.inc").write_text("\n".join(broker_func(k) for k in headers))
