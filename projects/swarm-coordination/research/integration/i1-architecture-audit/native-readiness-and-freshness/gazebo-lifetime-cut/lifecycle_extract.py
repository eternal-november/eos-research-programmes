# Run prior extraction as pinned dependency, then add source cuts.
import re
import hashlib
import sys
from pathlib import Path
root=Path(__file__).resolve().parent
def check_helper(name,expected):
    b=(root/name).read_bytes()
    assert hashlib.sha1(b"blob %d\0"%len(b)+b).hexdigest()==expected
    return b
helper=check_helper("extract.py","0f4c9591c18e0bb73548ff233416fdacdd6bba86")
check_helper("extend.py","396b56b0f15495329f9c64df50794cfaabc9f476")
exec(compile(helper,__file__,"exec"))
r=pin("SimulationRunner.cc","5de080e784f5027593e2c21bea374544c3ce7667")
v=pin("View.cc","09ac442984b52967b59e754a4740c5cd92b14c8d")
h=pin("ECM-detail.hh","ed0839761958284c52d09fa509375480534fbfc1")
e=pin("EntityComponentManager.cc","e31cb98a1e1a5d160d88ffb56359768fd7709b04")
def body(s,start):
    a=s.index(start)
    end=re.search(r"^/{30,}[ \t]*$",s[a:],re.M)
    return s[a:a+end.start()] if end else s[a:s.index("\n}",a)+3]
keys=["void View::AddEntity(", "void View::AddComponent", "bool View::RemoveEntity", "bool View::AddEntityToRemoved"]
(output/"view.inc").write_text("\n".join(body(v,k) for k in keys))
keys=["void EntityComponentManager::RequestRemoveEntity(", "void EntityComponentManager::UpdateViews(",
      "bool EntityComponentManager::IsMarkedForRemoval(", "void EntityComponentManager::ProcessRemoveEntityRequests(",
      "void EntityComponentManager::RequestRemoveEntities()", "void EntityComponentManager::RebuildViews()",
      "void EntityComponentManager::AddEntityToMessage(msgs::SerializedStateMap",
      "void EntityComponentManager::State(", "bool EntityComponentManager::HasEntitiesMarkedForRemoval()"]
(output/"ecm.inc").write_text("\n".join(body(e,k) for k in keys))
prefix="template<typename ...ComponentTypeTs>\n"
selection=[prefix+"void EntityComponentManager::Each(",prefix+"void EntityComponentManager::EachRemoved("]
(output/"each.inc").write_text("\n".join(body(h,k) for k in selection))
post=body(scene,"void SceneBroadcaster::PostUpdate(")
(output/"post.inc").write_text(post+"\n"+body(scene,"void SceneBroadcasterPrivate::SceneGraphRemoveEntities("))
(output/"step.inc").write_text(body(r,"void SimulationRunner::Step("))
