// Univariate rational sign cells. Points can be rational or an irreducible
// quadratic root; only rational values are ever issued to the driver.
import {add,sub,mul,div,cmp,rat,show,zero} from '../interruptible-hybrid/source.mjs';

const two=rat(2n),abs=x=>x<0n?-x:x;
const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;};
const sign=x=>x<0n?-1:x>0n?1:0;
const neg=x=>sub(zero,x);
const average=(a,b)=>div(add(a,b),two);
const makeR=value=>({type:'rational',value,lo:value,hi:value,key:'q:'+show(value)});
export const constant=x=>[x,zero,zero];
export const linear=(a,b)=>[a,b,zero];
export const plus=(p,q)=>p.map((a,i)=>add(a,q[i]));
export const scale=(a,p)=>p.map(x=>mul(a,x));
export const minus=(p,q)=>plus(p,scale(rat(-1n),q));
export const linProduct=(a,b)=>[mul(a[0],b[0]),add(mul(a[0],b[1]),mul(a[1],b[0])),mul(a[1],b[1])];
export const at=(p,u)=>add(p[0],mul(u,add(p[1],mul(u,p[2]))));

function integerCoefficients(p){
 const d=p.reduce((a,x)=>a*x[1],1n), raw=p.map(([n,k])=>n*(d/k));
 const g=raw.reduce(gcd,0n);
 if(!g)return raw;
 const first=[...raw].reverse().find(x=>x!==0n);
 return raw.map(x=>x/(first<0n?-g:g));
}
function sqrtFloor(n,tick){
 if(n<2n)return n;
 let x=1n << BigInt(Math.ceil(n.toString(2).length/2));
 for(;;){
   tick();const next=(x+n/x)>>1n;
   if(next>=x)return x;
   x=next;
 }
}
// Compare a chosen irreducible root with a rational without a floating
// approximation. The primitive polynomial has positive leading coefficient.
function compareAQ(x,q){
 const [c,b,a]=x.primitive,v=rat(-b,2n*a), side=cmp(q,v);
 if(x.side<0&&side>=0)return -1;
 if(x.side>0&&side<=0)return 1;
 const f=at([rat(c),rat(b),rat(a)],q);
 return x.side<0?cmp(f,zero):-cmp(f,zero);
}
function refine(x,tick){
 if(x.type==='rational')return;
 tick();const r=average(x.lo,x.hi),det=compareAQ(x,r);
 if(det===0)throw Error('a nonrational root acquired a rational value');
 if(det<0)x.hi=r;else x.lo=r;
}
function compare(a,b,tick){
 if(a.key===b.key)return 0;
 if(a.type==='rational'&&b.type==='rational')return cmp(a.value,b.value);
 if(a.type==='rational')return -compareAQ(b,a.value);
 if(b.type==='rational')return compareAQ(a,b.value);
 for(;;){
   if(cmp(a.hi,b.lo)<=0)return -1;
   if(cmp(a.lo,b.hi)>=0)return 1;
   refine(a,tick);refine(b,tick);
 }
}
function roots(p,lo,hi,tick){
 const [c,b,a]=integerCoefficients(p);
 if(a===0n)return b===0n?[]:[makeR(rat(-c,b))];
 const Δ=b*b-4n*a*c;
 if(Δ<0n)return [];
 const t=sqrtFloor(Δ,tick);
 if(t*t===Δ)return t===0n?[makeR(rat(-b,2n*a))]:
   [makeR(rat(-b-t,2n*a)),makeR(rat(-b+t,2n*a))];
 return [-1,1].map(side=>({type:'quadratic-irrational',primitive:[c,b,a],side,
        key:'q2:'+String(c)+','+String(b)+','+String(a)+':'+side,lo,hi}));
}
function between(a,b,tick){
 while(cmp(a.hi,b.lo)>=0){
    if(a.type==='rational'&&b.type==='rational')throw Error('unordered distinct rational boundaries');
    refine(a,tick);refine(b,tick);
 }
 return average(a.hi,b.lo);
}
export function signAt(p,point){
 if(point.type==='rational')return cmp(at(p,point.value),zero);
 const [c,b,a]=point.primitive;
 const s=sub(p[1],mul(p[2],rat(b,a))),r=sub(p[0],mul(p[2],rat(c,a)));
 const v=cmp(s,zero);
 return !v?cmp(r,zero):v*compareAQ(point,div(neg(r),s));
}
export function cells(polys,lo,hi,tick){
 const a=makeR(lo),b=makeR(hi),found=new Map([[a.key,a],[b.key,b]]);
 for(const p of polys){
   tick();
   for(const r of roots(p,lo,hi,tick))
     if(compare(r,a,tick)>=0&&compare(r,b,tick)<=0&&!found.has(r.key))found.set(r.key,r);
 }
 const ordered=[...found.values()].sort((a,b)=>compare(a,b,tick)), all=[];
 for(const [i,x] of ordered.entries()){
   tick();
   if(i)all.push({kind:'open-cell',test:makeR(between(ordered[i-1],x,tick)),bounds:[ordered[i-1].key,x.key]});
   all.push({kind:x.type==='rational'?'rational-face':'irrational-face',test:x,bounds:[x.key]});
 }
 return all;
}
