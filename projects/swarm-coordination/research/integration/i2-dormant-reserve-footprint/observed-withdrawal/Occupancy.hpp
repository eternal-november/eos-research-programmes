#pragma once
#include "scene.hpp"
constexpr Pt centered{100,50}, bay{103,50};
constexpr I deadline=90, report=60;
// Courier speed <=1. Any on-time traversal must reach the closed
// collision slab y=52 by t=88, since y=50 at time <=90.
// Latest possible constant unit-speed departure is t=65.
constexpr I latestFirstContact=deadline-2;
static_assert(latestFirstContact==88);
struct Device {
  Pt placed;
  I stagedAt=28;
  I mayWithdrawAt;
  bool active=false;
  bool released=false;
  I withdrawAt=-1;
  Device(Pt start,I grant):placed(start),mayWithdrawAt(grant){
    assert(start==centered||start==bay);
    assert(clear(start,start,false));
  }
  void activate(I at){
    assert(at>=stagedAt);
    active=true;
  }
  bool withdraw(I begin){
    if(placed==bay || begin<mayWithdrawAt || begin<report)return false;
    // Only axis-aligned native physical surrogate motion, at unit speed.
    assert(clear(centered,bay,false));
    withdrawAt=begin;released=true;
    return true;
  }
  // Earliest measured separation for two closed half-width-one squares
  // at t=88. At equality touching still fails.
  I xAt(I t) const {
    if(placed==bay)return bay.x;
    return centered.x+(withdrawAt<0?0:lo(3,hi(0,t-withdrawAt)));
  }
};
bool safeRefuge(const Device& r){
  assert(clear(alt,south,false));  // enclosure and no panel on this segment
  // Latest unit-speed approach is disjoint above 52. At and after 52 the
  // relay moves monotonically away, so sufficient and necessary there.
  return dist(r.xAt(latestFirstContact),100)>2;
}
bool directFeasible(Pt pose,I release){
  // Independent exact reachability check on the straight contract.
  // Enumerate departures; monotone device x and body-to-refuge trajectory.
  for(I start=report;start+25<=deadline;++start){
    I firstTouch=start+23;
    I separation=pose==bay?3:lo(3,hi(0,firstTouch-release));
    if(separation>2)return true;
  }
  return false;
}

#include <algorithm>
#include <cstddef>
#include <numeric>
#include <utility>
#include <vector>
struct Rat {
  I n,d;
  Rat(I n0=0,I d0=1){
    assert(d0!=0);
    if(d0<0){n0=-n0;d0=-d0;}
    auto g=std::gcd(n0,d0);n=n0/g;d=d0/g;
  }
  // All operands are computed from the fixed, checked small timings and
  // coordinates; ordinary exact integer products remain far below int64.
  friend Rat operator+(Rat a,Rat b){return {a.n*b.d+b.n*a.d,a.d*b.d};}
  friend Rat operator-(Rat a){return {-a.n,a.d};}
  friend Rat operator-(Rat a,Rat b){return a+(-b);}
  friend Rat operator*(Rat a,Rat b){return {a.n*b.n,a.d*b.d};}
  friend Rat operator/(Rat a,Rat b){return {a.n*b.d,a.d*b.n};}
  friend bool operator==(Rat a,Rat b){return a.n==b.n&&a.d==b.d;}
  friend bool operator<(Rat a,Rat b){return a.n*b.d<b.n*a.d;}
  friend bool operator>(Rat a,Rat b){return b<a;}
  friend bool operator<=(Rat a,Rat b){return !(b<a);}
  friend bool operator>=(Rat a,Rat b){return !(a<b);}
};
struct Knot { Rat t,x,y; };
Rat relayX(const Device& r,Rat t) {
  if(r.placed==bay)return 103;
  if(r.withdrawAt<0 || t<=r.withdrawAt)return 100;
  if(t>=r.withdrawAt+3)return 103;
  return 100+t-r.withdrawAt;
}
Rat absrat(Rat a){return a>=0?a:-a;}
bool boundSlab(Rat a,Rat b,Rat& lower,Rat& upper){
  // Constraint |a+(b-a)u| <=2 on a common normalized segment cut.
  if(a==b)return absrat(a)<=2;
  Rat at0=(-2-a)/(b-a), at1=(2-a)/(b-a);
  if(at0>at1)std::swap(at0,at1);
  if(at0>lower)lower=at0;
  if(at1<upper)upper=at1;
  return lower<=upper;
}
bool verifyPath(const Device& r, const std::vector<Knot>& path,bool complete=true){
  assert((path.front().x==100&&path.front().y==75&&path.front().t==60));
  if(complete)assert((path.back().x==100&&path.back().y==50&&path.back().t<=90));
  for(size_t i=1;i<path.size();++i){
    const auto a=path[i-1],b=path[i];
    assert(b.t>a.t&&absrat(a.x-b.x)+absrat(a.y-b.y)<=b.t-a.t);
    for(auto p:{a,b})assert(p.x>=97&&p.x<=103&&p.y>=47&&p.y<=103);
    // Both motions are affine between breakpoints. The containing
    // rectangle is convex, so endpoint wall checks cover the span.
    std::vector<Rat> cuts{a.t,b.t};
    if(r.withdrawAt>=0)
      for(Rat k:{Rat(r.withdrawAt),Rat(r.withdrawAt+3)})if(a.t<k&&k<b.t)cuts.push_back(k);
    std::sort(cuts.begin(),cuts.end());
    for(size_t j=1;j<cuts.size();++j){
      auto offset=[&](Rat at){
        const Rat u=(at-a.t)/(b.t-a.t);
        return std::pair<Rat,Rat>{a.x+u*(b.x-a.x)-relayX(r,at),a.y+u*(b.y-a.y)-50};
      };
      auto [x1,y1]=offset(cuts[j-1]);auto [x2,y2]=offset(cuts[j]);
      Rat l=0,h=1;
      if(boundSlab(x1,x2,l,h)&&boundSlab(y1,y2,l,h))return false;
    }
  }
  return true;
}
const std::vector<Knot> centerPath{{60,100,75},{65,100,75},{90,100,50}};
const std::vector<Knot> widerPath{{60,100,75},{Rat(125,2),Rat(195,2),75},
  {87,Rat(195,2),Rat(101,2)},{88,98,50},{90,100,50}};
bool fullRefuge(const Device& r,bool lateral){
  if(verifyPath(r,centerPath))return true;
  if(!lateral)return false;
  if(verifyPath(r,widerPath))return true;
  // Both sets of impossible cases have a complete discriminator:
  // denied center-line alone, or final goal physically occupied.
  assert(dist(r.xAt(90),100)<=2);
  return false;
}
