// Per-hold qualification. Path evidence is entirely analyzer-owned.
// A crossing creates a specification atom, not an interrupt, sensor or command.
import {add,cmp,mul,neg,show,zero} from '../rational.mjs';
import {asTimed,allNonnegative,certifyRoots,componentPath,endpoint,linear,originalPath,
 proposedRoots,vector} from './polynomial.mjs';
import {need,transitions,unset} from './source.mjs';

export const roots=m=>m.D.initial.map(z=>({x:z.box.map(([lo])=>lo),t:zero,g:z.g,w:BigInt(z.w)}));
function facet(m,quantities,law,terms,bound){
 const a=m.D.state.map(()=>zero);let bias=bound;
 for(const [k,w] of terms){
   const i=m.D.state.indexOf(k);
   if(i>=0)a[i]=add(a[i],neg(w));
   else{
     const f=law[k];need(f,'undeclared original affine facet quantity');
     for(const [j,c] of f.a.entries())a[j]=add(a[j],neg(mul(w,c)));
     bias=add(bias,neg(mul(w,f.c[0])));
   }
 }
 return linear(quantities,a,bias);
}

// The submitted opaque digest does not attest to a particular tape. These
// cuts must all be obtained from the checked authored path, not from it.
function eventPoints(m,path,T,op,tick){
 const out=[];
 for(const [event,g] of m.guards){
   tick();const p=linear(path,g.a,neg(g.b));
   const proof=certifyRoots(p,T,proposedRoots(p,T));
   for(const c of proof)out.push({at:c.time,atom:{kind:'crossing',event,direction:c.direction,operation:op}});
 }
 out.sort((p,q)=>Number(cmp(p.at,q.at)));
 if(out.some((p,i)=>i&&cmp(p.at,out[i-1].at)===0n))
   unset('unqualified-native-crossing-tie','coincident interior crossings have no supplied native total order');
 return out;
}
function clockedPiece(path,lo,hi,start,atom){
 return {t:asTimed(add(start,hi)),x:endpoint(path,lo),l:endpoint(path,hi),r:endpoint(path,hi),
    atom,path,lo,hi};
}
export function held(m,s,op,native,tick){
 tick();const T=m.durations.get(op),M=transitions(m,op);
 const p=native?originalPath(M.A,M.b,s.x):componentPath(M.A,M.b,s.x);
 const safe=m.D.safe.every(({terms,bound})=>allNonnegative(facet(m,p,M.f,terms,bound),zero,T));
 const end=vector(p,T),t=add(s.t,T);
 if(!safe)return {bad:'original continuous whole-hold safety',operation:op,end};
 const goal=m.D.goal.every(({terms,bound})=>allNonnegative(facet(m,p,M.f,terms,bound),T,T));
 const physical=eventPoints(m,p,T,op,tick);
 const path=m.axes.map(i=>p[i]);
 const before=[clockedPiece(path,zero,zero,s.t,{kind:'issued',operation:op})];let lo=zero;
 for(const {at,atom} of physical){
    before.push(clockedPiece(path,lo,at,s.t,atom));
    lo=at;
 }
 return {before,after:{x:end,t,goal,g:s.g,w:s.w},outcomes:m.reports(end,op).map(label=>({
    label,piece:clockedPiece(path,lo,T,s.t,{kind:'delivered',operation:op})
 }))};
}
export const pretty=pieces=>pieces.map(p=>({at:show({n:p.t[0],d:p.t[1]}),...p.atom}));
export const hostKey=report=>JSON.stringify([report]);
