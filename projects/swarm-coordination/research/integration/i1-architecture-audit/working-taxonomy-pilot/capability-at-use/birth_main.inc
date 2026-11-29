int main(){
  for(int split=0;split<2;++split){
    Trial t;t.start();auto old=t.claim();
    t.submit(true);
    if(split)assert(!t.drain()&&!t.r.entityCompMgr.HasEntity(t.watched));
    t.submit(false);
    const bool birth=t.drain();
    assert(t.r.entityCompMgr.HasEntity(t.watched));
    const bool late=t.r.entityCompMgr.dataPtr->newlyCreatedEntities.contains(t.watched);
    auto now=t.claim();
    assert(old.world_gen==now.world_gen && old.id==now.id && birth==bool(split) && !late);
    const auto unrelated=t.r.entityCompMgr.CreateEntity();
    assert(t.r.entityCompMgr.HasEntity(unrelated) && unrelated!=t.watched);
    std::cout<<"birth "<<split<<" "<<old.world_gen<<" "<<old.id<<" "<<old.allocation_gen
      <<" "<<now.allocation_gen<<" "<<birth<<" "<<late<<" "<<unrelated<<"\n";
  }
}
