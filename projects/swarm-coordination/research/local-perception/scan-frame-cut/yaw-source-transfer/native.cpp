#include "tf2/buffer_core.hpp"
#include <cassert>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <string>

using tf2::timeFromSec;
using Buffer=tf2::BufferCore;

void sample(Buffer& b, const std::string &parent, int tick,
            double half_angle_t, const std::string &authority) {
  geometry_msgs::msg::TransformStamped x;
  x.header.frame_id=parent;
  x.header.stamp.sec=tick;
  x.child_frame_id="carrier";
  const double n=std::sqrt(1+half_angle_t*half_angle_t);
  x.transform.rotation.z=half_angle_t/n;
  x.transform.rotation.w=1/n;
  assert(b.setTransform(x,authority));
}

double relative(const Buffer& b,const std::string &parent,int acquired,int target) {
  auto x=b.lookupTransform("carrier",timeFromSec(target),"carrier",timeFromSec(acquired),parent);
  assert(x.header.stamp.sec==target);
  auto q=x.transform.rotation;
  const double t=-q.z/q.w;
  return std::abs(t)<1e-14 ? 0 : t;
}

int main() {
  Buffer stable, reset, survey0, survey1, same_label, missing, survey2;
  sample(stable,"odom",1,0,"active"); sample(stable,"odom",3,0,"active");
  sample(reset,"odom",1,0,"old"); sample(reset,"odom",3,0,"active");
  sample(same_label,"odom",1,0,"active"); sample(same_label,"odom",3,0,"active");
  sample(survey0,"survey",1,0,"local_survey"); sample(survey0,"survey",3,0,"local_survey");
  sample(survey1,"survey",1,0,"local_survey"); sample(survey1,"survey",3,.1,"local_survey");
  sample(survey2,"survey",1,0,"local_survey"); sample(survey2,"survey",3,.05,"local_survey");
  sample(missing,"odom",1,0,"active");
  assert(stable.allFramesAsYAML(timeFromSec(4))==reset.allFramesAsYAML(timeFromSec(4)));
  assert(stable.allFramesAsYAML(timeFromSec(4))==same_label.allFramesAsYAML(timeFromSec(4)));
  assert(relative(stable,"odom",1,3)==relative(reset,"odom",1,3));
  assert(relative(stable,"odom",1,2)==relative(reset,"odom",1,2));
  const double t=relative(survey1,"survey",1,3);
  assert(std::abs(t-.1)<1e-14);
  std::cout<<std::fixed<<std::setprecision(9);
  std::cout<<"stable "<<relative(stable,"odom",1,3)<<"\n"
           <<"reset "<<relative(reset,"odom",1,3)<<"\n"
           <<"same_label "<<relative(same_label,"odom",1,3)<<"\n"
           <<"survey_stable "<<relative(survey0,"survey",1,3)<<"\n"
           <<"survey_reset "<<t<<"\n"
           <<"survey_small "<<relative(survey2,"survey",1,3)<<"\n"
           <<"interpolation "<<relative(reset,"odom",1,2)<<"\n";
  try {
    (void) relative(missing,"odom",1,3);
    assert(false);
  } catch (const tf2::ExtrapolationException &) {
    std::cout<<"missing extrapolation\n";
  }
  std::cout<<"matched latest broadcaster diagnostic\n";
}
