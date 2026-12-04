// Specification-side direct quantification over qualified native tapes.
import {add,cmp,sub,satisfies,show} from '../interruptible-hybrid/source.mjs';

function satisfiesSelector(e,s){
 if(!e||e.kind!==s.kind)return false;
 for(const k of Object.keys(s))if(e[k]!==s[k])return false;
 return true;
}
const noMemo=()=>{};
const affineSpan=(safe,p)=>satisfies(safe,p.x)&&satisfies(safe,p.l);
export function interpretTape(clauses,tape,complete,tick=noMemo,spanHolds=affineSpan){
 // Each positive-duration span is the original constant-velocity segment up
 // to its left limit. Between its l and r the event is instantaneous.
 let trigger=0;const pending=[];
 for(let i=0;i<tape.length;i++){
   const b=tape[i],start=b.t;if(b.atom===null)continue;
   ++trigger;
   for(const r of clauses){
     tick();if(!satisfiesSelector(b.atom,r.trigger))continue;
     const ob={rule:r.id,trigger,since:show(start)};
     const bad=(reason,at,cut)=>({status:'bad-prefix',witness:{...ob,reason,at:show(at),cut}});
     if(!satisfies(r.safe,b.r))return bad('unsafe-after-trigger',start,'after-primitive');
     let response=false;
     for(let j=i+1;j<tape.length;j++){
       tick();const a=tape[j],age=sub(a.t,start);
       if(cmp(age,r.max)>0)return bad('response-window-closed',add(start,r.max),'past-closed-deadline');
       // The default is exact for affine pieces. A different native
       // producer must justify this predicate over the entire segment,
       // not just the values at its endpoints.
       if(!spanHolds(r.safe,a))return bad('unsafe-before-response',a.t,
          spanHolds===affineSpan?'flow-through-left-limit':'within-qualified-span');
       if(cmp(age,r.min)>=0&&satisfiesSelector(a.atom,r.response)){response=true;break;}
       if(!satisfies(r.safe,a.r))return bad('unsafe-before-response',a.t,'after-primitive');
     }
     if(!response)pending.push(ob);
   }
 }
 if(complete&&pending.length)return {status:'bad-prefix',witness:{...pending[0],
    reason:'settled-with-undischarged-obligation',at:show(tape.at(-1).t),cut:'termination'}};
 return {status:pending.length?'pending':complete?'satisfied':'clear-prefix',pending};
}
