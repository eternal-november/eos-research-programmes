#include <cassert>
#include <iostream>
#include <vector>
#include <utility>
#include <string>
#include <memory>
#include <map>
#define RCLCPP_WARN(...) ((void)0)
namespace geometry_msgs { namespace msg { using Pose=double; } }
namespace KDL {
struct Frame { double x=0; Frame operator*(Frame y) const {return {x+y.x};} };
}
namespace tf2 {
void fromMsg(double d,KDL::Frame& f) { f.x=d; }
double toMsg(KDL::Frame f) {return f.x;}
}
namespace gazebo_ros {template<class T> T Convert(double x) {return x;}}
namespace gazebo {namespace msgs {double ConvertIgn(double x) {return x;}}}
namespace ariac_msgs { namespace msg {
struct CompetitionState {enum {STARTED,ENDED};};
struct Order {enum {ASSEMBLY,COMBINED};};
struct AssemblyTask {enum {AS1,AS2,AS3,AS4};};
struct AGVStatus {enum {ASSEMBLY_FRONT,ASSEMBLY_BACK,AWAY};};
struct PartPose { struct {int type=0,color=0;} part; double pose=0;};
} namespace srv {
struct GetPreAssemblyPoses {
 struct Request {using SharedPtr=std::shared_ptr<Request>; std::string order_id;};
 struct Response {using SharedPtr=std::shared_ptr<Response>;
                  bool valid_id=false,agv_at_station=false;
                  std::vector<msg::PartPose> parts;};
};
}}
namespace ariac_common {
struct Order {
 bool used=false;
 std::string GetId() const {return "next";}
 int GetType() const {return ariac_msgs::msg::Order::ASSEMBLY;}
 bool WasPreAssemblyServiceCalled() const {return used;}
 void SetPreAssemblyServiceCalled() {used=true;}
 const Order* GetAssemblyTask() const {return this;}
 const Order* GetCombinedTask() const {return this;}
 int GetStation() const {return ariac_msgs::msg::AssemblyTask::AS1;}
};
}
struct Model{std::string name() const {return "red valve";} double pose() const {return 7;}};
struct Image{
 int count=0;
 int model_size() const {return count;}
 Model model(int) const {return {};}
 double pose() const {return 2;}
};
using ConstLogicalCameraImagePtr=std::shared_ptr<const Image>;
struct TaskManagerPluginPrivate {
 int current_state_=ariac_msgs::msg::CompetitionState::STARTED;
 std::nullptr_t ros_node_=nullptr;
 std::vector<std::shared_ptr<ariac_common::Order>> all_orders_;
 int agv1_location_=ariac_msgs::msg::AGVStatus::AWAY;
 int agv2_location_=ariac_msgs::msg::AGVStatus::AWAY;
 int agv3_location_=ariac_msgs::msg::AGVStatus::AWAY;
 int agv4_location_=ariac_msgs::msg::AGVStatus::AWAY;
 std::map<int, Image> agv_tray_images_;
 void AGV1TraySensorCallback(ConstLogicalCameraImagePtr&);
 std::vector<std::pair<std::string,int>> part_types_={{"valve",2}};
 std::vector<std::pair<std::string,int>> part_colors_={{"red",4}};
 void GetPreAssemblyPoses(ariac_msgs::srv::GetPreAssemblyPoses::Request::SharedPtr,
                          ariac_msgs::srv::GetPreAssemblyPoses::Response::SharedPtr);
};
#include "one_shot.inc"
int main(){
  for(bool arrived:{false,true}){
    TaskManagerPluginPrivate p;
    auto order=std::make_shared<ariac_common::Order>();
    p.all_orders_.push_back(order);
    if(arrived) p.agv1_location_=ariac_msgs::msg::AGVStatus::ASSEMBLY_FRONT;
    using S=ariac_msgs::srv::GetPreAssemblyPoses;
    auto query=[&](){
      auto out=std::make_shared<S::Response>();
      p.GetPreAssemblyPoses(std::make_shared<S::Request>(S::Request{"next"}),out);
      return *out;
    };
    auto first=query();
    assert(first.valid_id && first.parts.empty());
    assert(first.agv_at_station==arrived && order->used==arrived);
    p.agv1_location_=ariac_msgs::msg::AGVStatus::ASSEMBLY_FRONT;
    ConstLogicalCameraImagePtr input=std::make_shared<Image>(Image{1});
    p.AGV1TraySensorCallback(input); // actual internal input callback, authored message
    auto next=query();
    assert(next.valid_id==!arrived);
    assert(next.parts.size()==unsigned(!arrived));
    if(!arrived) assert(next.parts.front().pose==9);
    std::cout<<"first AGV present "<<arrived<<"; prior empty read consumed admission "
             <<arrived<<"; later record returned "<<!arrived<<"\n";
  }
}
