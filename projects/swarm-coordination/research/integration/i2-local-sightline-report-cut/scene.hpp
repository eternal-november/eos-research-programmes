#pragma once
#include <array>
#include <cassert>
using I=long long;
struct Pt { I x,y; bool operator==(const Pt& v) const{return x==v.x&&y==v.y;} };
struct Rect { I x0,y0,x1,y1; };
constexpr Pt inspection{100,100}, alt{100,75}, north{125,100}, south{100,50};
constexpr Rect vertical{96,46,104,104}, east{96,96,129,104}, gate{96,87,104,88};
I lo(I a,I b){return a<b?a:b;} I hi(I a,I b){return a>b?a:b;}
I dist(I a,I b){return hi(a,b)-lo(a,b);}
bool encloses(Rect r,Rect s){return r.x0<=s.x0&&r.y0<=s.y0&&s.x1<=r.x1&&s.y1<=r.y1;}
bool intersects(Rect r,Rect s){return lo(r.x1,s.x1)>=hi(r.x0,s.x0)&&lo(r.y1,s.y1)>=hi(r.y0,s.y0);}
Rect sweep(Pt a,Pt b,I radius){
 assert(a.x==b.x||a.y==b.y);
 return {lo(a.x,b.x)-radius,lo(a.y,b.y)-radius,hi(a.x,b.x)+radius,hi(a.y,b.y)+radius};
}
bool clear(Pt a,Pt b,bool shutter){
 auto tube=sweep(a,b,1);
 return (encloses(vertical,tube)||encloses(east,tube))&&(!shutter||!intersects(tube,gate));
}
bool gateSurfaceScan(bool shutter) {
 // At inspection, the bounded local rectangular beam reaches the entire
 // possible shutter chord. It has no claim about the rest of either map.
 const auto beam=sweep(inspection,{100,84},0);
 assert(encloses(vertical,beam)&&intersects(beam,gate));
 return shutter&&intersects(beam,gate);
}
bool beaconFromRelay(Pt body,bool shutter) {
 // Positive identity is an authored qualified beacon, not RSSI. All
 // positions at this read are in the two supplied vertical stop regions.
 assert(body.x==south.x);
 if(dist(body.y,south.y)>30)return false;
 const auto beam=sweep(south,body,0);
 return encloses(vertical,beam)&&(!shutter||!intersects(beam,gate));
}
struct Courier {
 Pt body=inspection; I tick=0;
 bool shutter; bool committed=false;
 explicit Courier(bool closed):shutter(closed){}
 bool go(Pt target,I end) {
   assert(end>=tick && dist(body.x,target.x)+dist(body.y,target.y)<=end-tick);
   if(committed && end<=60 && !(target==body))return false;
   if(!clear(body,target,shutter))return false;
   body=target;tick=end;return true;
 }
};
