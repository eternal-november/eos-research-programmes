from hashlib import sha1
from pathlib import Path
raw=Path("task_manager_plugin.cpp").read_bytes()
assert sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()=="4b6bc2cea406d4813145d9f565318a4ebe345be8"
s=raw.decode()
names=["SubmitOrderServiceCallback","SetSensorsHealth","SetRobotsHealth",
       "ProcessOnSubmissionOrders","ProcessOnSubmissionSensorBlackouts",
       "ProcessOnSubmissionRobotMalfunctions","UpdateSensorsHealth","UpdateRobotsHealth"]
license=s[:s.index("*/")+2]
pieces=[]
for name in names:
    i=s.index("TaskManagerPlugin::"+name+"(")
    a=s.index("\n    {",i)
    b=s.index("\n    }",a)+6
    pieces.append(("bool " if name.startswith("Submit") else "void ")+s[i:b]+"\n")
up=s[s.index("            ProcessOrdersToAnnounce();"):s.index("        impl_->last_on_update_time_")]
assert up.index("ProcessOrdersToAnnounce();") < up.index("ProcessChallengesToAnnounce();") < up.index("UpdateSensorsHealth();")
challenge=s[s.index("    void TaskManagerPlugin::ProcessChallengesToAnnounce()"):]
assert challenge.index("ProcessOnSubmissionSensorBlackouts();") < challenge.index("ProcessOnSubmissionRobotMalfunctions();")
Path("selected.inc").write_text(license+"\n"+"\n".join(pieces))
camera=Path("ariac_camera_plugin.cpp").read_bytes()
assert sha1(f"blob {len(camera)}\0".encode()+camera).hexdigest()=="6813b084f9d45cb173f5796c08541eb20180a7ff"
s=camera.decode()
a=s.index("if (impl_->publish_sensor_data_)")
b=s.index("void AriacCameraPlugin::OnNewDepthFrame",a)
frame=s[a:b]
assert "impl_->image_pub_.publish(impl_->image_msg_)" in frame
assert "blank_msg->header =  impl_->image_msg_.header" in frame
assert "cv::Scalar(0, 0, 0)" in frame and "impl_->image_pub_.publish(blank_msg)" in frame
assert "impl_->publish_sensor_data_ = msg->camera;" in s
start=raw.index(b"    void TaskManagerPluginPrivate::GetPreAssemblyPoses(")
pos=raw.index(b"\n    }",start)+6
Path("one_shot.inc").write_text(license+"\n"+raw[start:pos].decode()+"\n")
s=raw.decode()
i=s.index("    void TaskManagerPluginPrivate::AGV1TraySensorCallback(")
j=s.index("\n    }",i)+6
subscription='Subscribe(tray1_topic, &TaskManagerPluginPrivate::AGV1TraySensorCallback, impl_.get())'
assert subscription in s
with Path("one_shot.inc").open("a") as f:
    f.write(s[i:j]+"\n")
