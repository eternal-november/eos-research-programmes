#include <algorithm>
#include <cassert>
#include <iostream>
#include <memory>
#include <mutex>
#include <string>
#include <vector>
#define RCLCPP_WARN(...) ((void)0)
#define RCLCPP_INFO_STREAM(...) ((void)0)
namespace ariac_msgs { namespace srv {
struct SubmitOrder {
  struct Request { std::string order_id; };
  struct Response { bool success=false; std::string message; };
};
} namespace msg {
struct CompetitionState { enum {STARTED, ENDED}; };
struct Sensors {bool break_beam,proximity,laser_profiler,lidar,camera,logical_camera;};
struct Robots {bool ceiling_robot,floor_robot;};
}}
struct Order {
  std::string id;
  bool submitted=false, announced=false;
  double ti=0;
  const auto& GetId() const {return id;}
  void SetIsSubmitted() {submitted=true;}
  void SetSubmittedTime(double t) {ti=t;}
  const auto& GetOrderId() const {return id;}
  bool IsAnnounced() const {return announced;}
  void SetAnnouncedTime(double t) {ti=t;}
  void SetIsAnnounced() {announced=true;}
  bool GetKittingTask() const {return true;}
  bool GetAssemblyTask() const {return false;}
  bool GetCombinedTask() const {return false;}
};
template<class T> struct Topic {
  std::vector<T> out;
  void publish(T x) {out.push_back(x);}
};
struct Trigger {
  std::string id;
  std::vector<std::string> disables;
  bool started=false;
  double ti=0;
  const auto& GetTriggerOrderId() const {return id;}
  bool HasStarted() const {return started;}
  double GetDuration() const {return 10;}
  const auto& GetSensorsToDisable() const {return disables;}
  const auto& GetRobotsToDisable() const {return disables;}
  void SetStartTime(double t) {ti=t;}
  void SetStarted() {started=true;}
};
struct Inputs {
  int current_state_=ariac_msgs::msg::CompetitionState::STARTED;
  unsigned score_calls=0;
  std::mutex lock_;
  double elapsed_time_=0;
  std::vector<std::string> trial_orders_,submitted_orders_;
  std::vector<std::shared_ptr<Order>> all_orders_,on_order_submission_orders_;
  std::vector<std::shared_ptr<Trigger>> on_submission_sensor_blackouts_,
      on_submission_robot_malfunctions_,in_progress_sensor_blackouts_,in_progress_robot_malfunctions_;
  auto flags() const {return std::make_pair(camera_sensor_health_,floor_robot_health_);}
  bool break_beam_sensor_health_=true, proximity_sensor_health_=true,
       laser_profiler_sensor_health_=true,lidar_sensor_health_=true,camera_sensor_health_=true,
       logical_camera_sensor_health_=true,ceiling_robot_health_=true,floor_robot_health_=true;
  int total_orders_=1;
  std::shared_ptr<Topic<std::string>> order_pub_=std::make_shared<Topic<std::string>>();
  std::shared_ptr<Topic<ariac_msgs::msg::Sensors>> sensor_health_pub_=std::make_shared<Topic<ariac_msgs::msg::Sensors>>();
  std::shared_ptr<Topic<ariac_msgs::msg::Robots>> robot_health_pub_=std::make_shared<Topic<ariac_msgs::msg::Robots>>();
  void ScoreKittingTask(std::shared_ptr<Order>,std::string) {++score_calls;}
  void ScoreAssemblyTask(std::shared_ptr<Order>,std::string) {assert(false);}
  void ScoreCombinedTask(std::shared_ptr<Order>,std::string) {assert(false);}
};
struct TaskManagerPlugin {
  std::unique_ptr<Inputs> impl_=std::make_unique<Inputs>();
  bool SubmitOrderServiceCallback(std::shared_ptr<ariac_msgs::srv::SubmitOrder::Request>,
                                  std::shared_ptr<ariac_msgs::srv::SubmitOrder::Response>);
  void SetRobotsHealth(const std::vector<std::string>&);
  void SetSensorsHealth(const std::vector<std::string>&);
  void ProcessOnSubmissionOrders();
  void ProcessOnSubmissionSensorBlackouts();
  void ProcessOnSubmissionRobotMalfunctions();
  void UpdateSensorsHealth();
  void UpdateRobotsHealth();
  static std::string BuildOrderMsg(const std::shared_ptr<Order>&) {return "successor-work";}
};
#include "selected.inc"
int main(){
  for(int branch:{0,1,2}){
    const bool settle=branch!=0, withdraw=branch!=2;
    TaskManagerPlugin c;
    auto &s=*c.impl_;
    auto original=std::make_shared<Order>(Order{"old"});
    auto successor=std::make_shared<Order>(Order{"old"});
    s.all_orders_.push_back(original);
    s.trial_orders_.push_back("old");
    s.on_order_submission_orders_.push_back(successor);
    if (withdraw) {
      s.on_submission_robot_malfunctions_.push_back(std::make_shared<Trigger>(
          Trigger{"old",{"floor_robot"}}));
      s.on_submission_sensor_blackouts_.push_back(std::make_shared<Trigger>(
          Trigger{"old",{"camera"}}));
    }
    using S=ariac_msgs::srv::SubmitOrder;
    auto submit=[&](std::string x){
      auto q=std::make_shared<S::Request>(S::Request{x});
      auto p=std::make_shared<S::Response>();
      assert(c.SubmitOrderServiceCallback(q,p));
      return p->success;
    };
    auto at=[&](double t){
      s.elapsed_time_=t;
      c.ProcessOnSubmissionOrders();
      c.ProcessOnSubmissionSensorBlackouts();
      c.ProcessOnSubmissionRobotMalfunctions();
      c.UpdateSensorsHealth();
      c.UpdateRobotsHealth();
    };
    auto trace=[&](const char* phase){
      const auto scope=s.flags();
      std::cout<<"CUT "<<branch<<" "<<s.elapsed_time_<<" "<<phase
        <<" "<<original->submitted<<" "<<successor->announced
        <<" "<<scope.first<<" "<<scope.second
        <<" "<<s.score_calls<<" "<<s.order_pub_->out.size()
        <<" "<<s.logical_camera_sensor_health_<<" "<<s.ceiling_robot_health_<<"\n";
    };
    at(5); trace("pre");
    assert(s.flags()==std::make_pair(true,true) && !successor->announced);
    assert(submit(settle?"old":"not-an-open-duty")==settle);
    assert(original->submitted==settle && s.score_calls==unsigned(settle));
    assert(s.flags()==std::make_pair(true,true) && !successor->announced);
    trace("after_submit");
    at(6); trace("after_update");
    const auto &s0=s.sensor_health_pub_->out.back();
    const auto &r0=s.robot_health_pub_->out.back();
    const bool lost=settle && withdraw;
    assert(s0.camera==!lost && r0.floor_robot==!lost && successor->announced==settle);
    assert(s0.logical_camera && r0.ceiling_robot);
    assert(s.order_pub_->out.size()==unsigned(settle));
    assert(s.in_progress_sensor_blackouts_.size()==unsigned(lost));
    assert(s.in_progress_robot_malfunctions_.size()==unsigned(lost));
    if(settle) {
      if (lost) assert(s.in_progress_sensor_blackouts_[0]->ti==6 && s.in_progress_robot_malfunctions_[0]->ti==6);
      assert(original->ti==5 && successor->ti==6);
      assert(!submit("old"));
      at(7); trace("after_repeat");
      assert(s.order_pub_->out.size()==1 && s.score_calls==1);
      assert(s.in_progress_sensor_blackouts_.size()==unsigned(lost) &&
             s.in_progress_robot_malfunctions_.size()==unsigned(lost));
    }
    std::cout<<"registered settlement "<<settle<<": next-cut camera "
             <<!lost<<", floor robot "<<!lost<<", next work announcement "<<settle<<"\n";
  }
}
