/*
 * Copyright (C) 2022 Open Source Robotics Foundation
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
*/
#include <cassert>
#include <deque>
#include <functional>
#include <iostream>
#include <memory>
#include <utility>

struct Worker {
  std::deque<std::function<void(int)>> q;
  template<class F> void schedule(F f){q.emplace_back(std::move(f));}
  void drain(){while(!q.empty()){auto f=std::move(q.front());q.pop_front();f(0);}}
};
struct Context {Worker w; Worker& worker(){return w;}};
enum class Status{Running,Canceled,Killed};
struct State{
  struct Log{void info(const char*){}};
  Status last=Status::Running;
  void update_status(Status s){last=s;}
  Log update_log(){return {};}
};
struct TriggerOnce {
  std::shared_ptr<bool> set=std::make_shared<bool>(false);
  std::function<void()> notify;
  void trigger() const {if(!*set){*set=true; notify();}}
};
struct Data {
  std::weak_ptr<Context> w_context;
  TriggerOnce finished;
  bool okay=true, automatic_cancel=true;
  ~Data()
    {
      if (const auto context = w_context.lock())
      {
        context->worker().schedule(
          [finished = std::move(this->finished)](const auto&)
          {
            finished.trigger();
          });
      }
    }
};
struct RobotUpdateHandle{
  struct ActionExecution{
    struct Pimpl{std::shared_ptr<Data> data;};
    std::shared_ptr<Pimpl> _pimpl;
    void set_automatic_cancel(bool on);
    void finished();
  };
};
struct PerformAction{
  struct Active:std::enable_shared_from_this<Active>{
    std::shared_ptr<State> _state=std::make_shared<State>();
    std::weak_ptr<Data> _execution_data;
    std::function<void()> _finished;
    void cancel();
    void kill();
  };
};

void RobotUpdateHandle::ActionExecution::set_automatic_cancel(bool on)
{
  if (_pimpl->data)
  {
    if (const auto context = _pimpl->data->w_context.lock())
    {
      context->worker().schedule(
        [on, self = _pimpl->data](const auto&)
        {
          self->automatic_cancel = on;
        });
    }
  }
}
void RobotUpdateHandle::ActionExecution::finished()
{
  if (_pimpl->data)
  {
    if (const auto context = _pimpl->data->w_context.lock())
    {
      context->worker().schedule(
        [finished = _pimpl->data->finished](const auto&)
        {
          finished.trigger();
        });
    }
  }
}
void PerformAction::Active::cancel()
{
  const auto self = shared_from_this();
  self->_state->update_status(Status::Canceled);
  self->_state->update_log().info("Received signal to cancel");
  if (auto data = self->_execution_data.lock())
  {
    data->okay = false;
    if (data->automatic_cancel)
    {
      data->finished.trigger();
    }
  }
  else
  {
    // If the action could not be obtained, then we will forcibly move on
    self->_finished();
  }
}
void PerformAction::Active::kill()
{
  const auto self = shared_from_this();
  self->_state->update_status(Status::Killed);
  self->_state->update_log().info("Received signal to kill");
  if (auto data = self->_execution_data.lock())
  {
    data->okay = false;
    // During a kill, we always immediately move on
    data->finished.trigger();
  }
  else
  {
    // If the action could not be obtained, then we will forcibly move on
    self->_finished();
  }
}

int audit(bool kill, bool applyManualBefore, bool releaseHandle, bool manual, bool show=false){
  auto c=std::make_shared<Context>();
  int n=0;
  auto d=std::make_shared<Data>();
  d->w_context=c; d->finished.notify=[&]{++n;};
  auto act=std::make_shared<PerformAction::Active>();
  act->_execution_data=d; act->_finished=[&]{++n;};
  RobotUpdateHandle::ActionExecution a{std::make_shared<RobotUpdateHandle::ActionExecution::Pimpl>()};
  a._pimpl->data=std::move(d);
  if(manual)a.set_automatic_cancel(false);
  if(applyManualBefore)c->worker().drain();
  if(kill)act->kill();else act->cancel();
  assert(act->_state->last==(kill?Status::Killed:Status::Canceled));
  assert(!a._pimpl->data->okay);
  assert(n==int(kill || !manual || !applyManualBefore));
  const int at_cancel=n;
  c->worker().drain();
  if(releaseHandle){
    a._pimpl->data.reset();
    c->worker().drain();
  }else{
    // The event has status Canceled/Killed before this authored
    // independent cleanup observation; now continue the good path.
    if(show)std::cout<<(kill?"kill ":"cancel ")<<at_cancel<<" "<<n<<"\n";
    a.finished();
    c->worker().drain();
    a._pimpl->data.reset();
    c->worker().drain();
  }
  assert(n==1);
  if(show && releaseHandle)std::cout<<(kill?"kill ":"cancel ")<<at_cancel<<" "<<n<<"\n";
  return n;
}
int main(int argc,char** argv){
  if(argc==2){
    const int m=std::stoi(argv[1]);assert(m>=0&&m<=3);
    audit(m==3,m!=2,m==1,m!=0,true);
    return 0;
  }
  int total=0;
  for(bool k:{false,true})for(bool before:{false,true})
    for(bool drop:{false,true})for(bool m:{false,true})total+=audit(k,before,drop,m);
  std::cout<<total<<" selected-function shim cases; event status is not cleanup\n";
}

