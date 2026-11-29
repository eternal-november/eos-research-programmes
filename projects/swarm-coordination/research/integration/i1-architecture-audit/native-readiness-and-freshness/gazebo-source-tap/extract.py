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
scene=pin("SceneBroadcaster.cc","cc1aa5194ecc17bfedaf64de4ffd438f6d2acd31")
(output/"scene.inc").write_text(literal_between(scene,"void SceneBroadcasterPrivate::PoseUpdate(","//////////////////////////////////////////////////"))
assert "using Entity = uint64_t;" in pin("Entity.hh","4ac16e82deffc7fed8e5ecc561d9240adb2a4f29")
assert re.search(r"uint32 id\s*=\s*3;",pin("pose.proto","ee9efe4aa8cf2e92d80137bd23b3a972c4d2e05f"))
assert hashlib.sha1(b"blob %d\0"%len((root/"parent.cc").read_bytes())+(root/"parent.cc").read_bytes()).hexdigest()=="16c7a8876670b8be985ecc41e89b0ecda8d3d510"
