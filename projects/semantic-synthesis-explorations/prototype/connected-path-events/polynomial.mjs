// Exact arithmetic shared by the two path producers, not a sampled trace.
// Quadratics are coefficient vectors [constant, linear, quadratic].
import {add,cmp,div,mul,neg,rational as Q,show,sub,zero} from '../rational.mjs';
import {mv,mm} from '../connected-continuous-laws/relation.mjs';
import {need,unset} from '../connected-continuous-laws/source.mjs';
export const asTimed=p=>[p.n,p.d];
export const asQ=p=>Q(p[0],p[1]);
const two=Q(2n,1n),four=Q(4n,1n);
export const value=([a,b,c],t)=>add(a,mul(t,add(b,mul(c,t))));
export const vector=(p,t)=>p.map(q=>value(q,t));
export const dot=(v,x)=>v.reduce((s,a,i)=>add(s,mul(a,x[i])),zero);
export function linear(p,a,b=zero){return [add(b,dot(a,p.map(x=>x[0]))),dot(a,p.map(x=>x[1])),dot(a,p.map(x=>x[2]))];}
const critical=p=>p[2].n?div(neg(p[1]),mul(two,p[2])):null;
const interior=(x,a,b)=>cmp(x,a)>0n&&cmp(x,b)<0n;
function turns(p,a,b){
 const m=critical(p);return m!==null&&interior(m,a,b)?[a,m,b]:[a,b];
}
export const allNonnegative=(p,a,b)=>turns(p,a,b).every(t=>value(p,t).n>=0n);
export const endpoint=(p,t)=>vector(p,t).map(asTimed);
// Trusted adapter: compute each pending halfspace over the same checked
// coefficients and local subinterval that generated the original event.
export function spanHolds(safe,{path=null,lo=null,hi=null,x}){
 return safe.every(({a,b})=>path===null?
    cmp(dot(a.map(asQ),x.map(asQ)),asQ(b))>=0n:
    allNonnegative(linear(path,a.map(asQ),neg(asQ(b))),lo,hi));
}
export function proveMode(A){
 if(mm(A,A).some(r=>r.some(p=>p.n!==0n)))
  unset('unqualified-continuous-event-profile','held law does not qualify for exact quadratic paths',{needs:'A^2=0 or a different validated path/event producer'});
}
// Derived evaluator, using the finite exponential of the connected law.
export function componentPath(A,b,x){
 const ax=mv(A,x),ab=mv(A,b);
 return x.map((v,i)=>[v,add(ax[i],b[i]),div(ab[i],two)]);
}
// Original evaluator separately builds and checks the coefficients of
// the actual original ODE: p' = A p + b, p(0) = x, term by term.
export function originalPath(A,b,x){
 const linear=mv(A,x).map((v,i)=>add(v,b[i]));
 const quadratic=mv(A,linear).map(v=>div(v,two));
 const tail=mv(A,quadratic);
 need(tail.every(v=>v.n===0n),'original differential identity has a nonzero higher coefficient');
 return x.map((v,i)=>[v,linear[i],quadratic[i]]);
}
function isqrt(n){
 if(n<2n)return n;
 let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
 for(;;){const y=(x+n/x)>>1n;if(y>=x)return x;x=y;}
}
function sqrt(p){
 if(p.n<0n)return null;
 const n=isqrt(p.n),d=isqrt(p.d);
 return n*n===p.n&&d*d===p.d?Q(n,d):null;
}
export function proposedRoots(p,T){
 const [a,b,c]=p;
 if(!c.n)return b.n?[div(neg(a),b)].filter(t=>interior(t,zero,T)):[];
 const q=sqrt(sub(mul(b,b),mul(four,mul(a,c))));
 if(q===null||!q.n)return []; // independent coverage check distinguishes tangent from absent or unresolved.
 return [q,neg(q)].map(d=>div(add(neg(b),d),mul(two,c))).filter(t=>interior(t,zero,T));
}
// A complete exact certificate, independently verified without using the
// quadratic formula. Strict monotonicity on each derivative-sign piece
// makes opposite endpoint signs both existence and uniqueness evidence.
// A critical point with zero value is a tangency, not a strict crossing.
export function certifyRoots(p,T,rs){
 const at0=value(p,zero),atT=value(p,T);
 if(!at0.n||!atT.n)unset('unqualified-native-crossing-boundary','guard meets a native hold boundary; ownership/tie law missing',
    {at:!at0.n?'start':'end'});
 need(rs.every(t=>interior(t,zero,T)&&!value(p,t).n),'false original root proposal');
 const spans=turns(p,zero,T), cert=[];
 for(let i=1;i<spans.length;i++){
    const a=spans[i-1],b=spans[i],u=value(p,a),v=value(p,b);
    const proposed=rs.filter(t=>interior(t,a,b));
    if(u.n*v.n<0n){
       if(proposed.length!==1)unset('unqualified-native-crossing-time',
          'strict crossing proved but its exact rational time is not qualified',{requiresExactRootBetween:[show(a),show(b)]});
       cert.push({time:proposed[0],direction:u.n<0n?'rise':'fall'});
    }else need(!proposed.length,'noncrossing segment cannot attest an event');
 }
 need(cert.length===rs.length,'stationary, duplicated or unowned root');
 return cert;
}
