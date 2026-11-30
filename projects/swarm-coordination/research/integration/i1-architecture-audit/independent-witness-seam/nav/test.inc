using namespace nav2_collision_monitor;
int main() {
 int p0,p1,end0,delta;
 while(std::cin>>p0>>p1>>end0>>delta){
   TF tf{p0,p1,delta,0};
   Scan sc;sc.tf_manager_=&tf;sc.base_shift_correction_=true;sc.global_frame_id_="map";
   sc.data_->header.stamp={0};sc.data_->ranges={float(end0-p0)};
   std::vector<Point> points;
   bool valid=sc.getSourceData({1},points);
   assert(valid && points.size()==1 && tf.called);
   std::cout<<points.front().x<<std::endl;
 }
}
