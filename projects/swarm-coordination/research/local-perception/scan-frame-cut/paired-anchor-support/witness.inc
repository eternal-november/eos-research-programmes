using namespace nav2_collision_monitor;
int main(){
  // Motion and transform provider remain those of the pinned-source
  // replay. These samples are deliberately controlled, not lidar data.
  for(int world=0;world<2;++world){
    int p1=world+1;int b0=8,b1=8-(2+world);
    TF tf{0,p1,b0,b1};
    auto sample=[&](float range,int ts,bool correction) {
      Scan sc;sc.tf_manager_=&tf;sc.base_shift_correction_=correction;
      sc.data_->header.stamp={ts};
      sc.data_->ranges={range};
      std::vector<Point> out;
      assert(sc.getSourceData({1},out)&&out.size()==1);
      return out.front().x;
    };
    // Same returned wall x and two calibration-sample projections in
    // both worlds despite the different actual target-time wall x.
    double wall = sample(4,0,true);
    double first= sample(3,0,true);
    double second=sample(5,0,true);
    double fresh=sample(float(4-p1),1,true);
    assert(wall==5&&first==4&&second==6&&fresh==3-world);
    std::cout<<world<<" "<<wall<<" "<<first<<" "<<second<<" "<<fresh<<"\n";
  }
}
