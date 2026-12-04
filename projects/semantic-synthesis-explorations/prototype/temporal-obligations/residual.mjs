// A path action on outstanding obligations, not a source of runtime callbacks.
import {add,cmp,show,sub,satisfies} from '../interruptible-hybrid/source.mjs';
export const openResidual=()=>({occurrence:0,pending:[],bad:null});
export const matches=(pattern,atom)=>atom!==null&&Object.entries(pattern).every(([k,v])=>atom[k]===v);
const failed=(q,p,reason,at,cut)=>({...q,bad:{rule:p.rule,trigger:p.trigger,since:show(p.since),reason,at:show(at),cut}});
// A piece starts in the previous cut's post-state. l is the end of an
// affine segment before its optional event; r is after that SAME event.
// Null atom is a proof-only interior cut, not a new event or clock read.
const affineSpan=(safe,p)=>satisfies(safe,p.x)&&satisfies(safe,p.l);
export function progress(R,q,piece,spanHolds=affineSpan){
 if(q.bad)return q;
 const {t,r,atom}=piece,k=q.occurrence+(atom===null?0:1),keep=[];
 for(const p of q.pending){
   const rule=R[p.index];
   if(cmp(t,p.deadline)>0)
      return failed(q,p,'response-window-closed',p.deadline,'past-closed-deadline');
   if(!spanHolds(rule.safe,piece))
      return failed(q,p,'unsafe-before-response',t,spanHolds===affineSpan?'flow-through-left-limit':'within-qualified-span');
   if(cmp(t,p.earliest)>=0&&matches(rule.response,atom))continue;
   if(!satisfies(rule.safe,r))
      return failed(q,p,'unsafe-before-response',t,'after-primitive');
   keep.push(p);
 }
 for(const [index,rule] of R.entries())if(matches(rule.trigger,atom)){
   const p={index,rule:rule.id,trigger:k,since:t,earliest:add(t,rule.min),deadline:add(t,rule.max)};
   if(!satisfies(rule.safe,r))return failed(q,p,'unsafe-after-trigger',t,'after-primitive');
   keep.push(p);
 }
 return {occurrence:k,pending:keep,bad:null};
}
export function finish(q,time){
 if(q.bad)return q.bad;
 if(!q.pending.length)return null;
 return failed(q,q.pending[0],'settled-with-undischarged-obligation',time,'termination').bad;
}
// Display only evidence, never used by the controller or its observations.
export const pendingAt=(q,t)=>q.pending.map(p=>({rule:p.rule,trigger:p.trigger,
  age:show(sub(t,p.since)),notBefore:show(p.earliest),due:show(p.deadline)}));
