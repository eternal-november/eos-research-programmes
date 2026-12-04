import {solveKnowledge} from '../interruptible-hybrid/knowledge-game.mjs';
import {openResidual,progress,finish} from '../temporal-obligations/residual.mjs';
import {readFamily,offerTicket,checked,require,stable,meter,PROGRAM,isDiagnostic} from './source.mjs';
import {checkReduction} from './law-evidence.mjs';
import {checkOriginalPlacement,manifest} from './original.mjs';

function analysis(m,tick){
 const memo=new Map();
 function close(xs){
   const groups=new Map(),seen=new Set();let good=false;
   while(xs.length){
     tick();const x=xs.pop();
     if(x.bad)return {bad:true};if(x.complete){good=true;continue;}
     const {n,id}=x.s,k=stable(x.s);if(seen.has(k))continue;seen.add(k);
     const w=m.scopes.get(id).native;
     if(n.wake==='client'){
       const lab=w.external(n);if(!groups.has(lab))groups.set(lab,[]);groups.get(lab).push(x.s);
     }else xs.push(...advance(x.s,null));
   }
   return {good,next:groups,bad:false};
 }
 function advance(s,a){
   const w=m.scopes.get(s.id).native;
   return w.search(s.n,a).map(e=>{
      if(e.bad)return e;
      const q=progress(w.R,s.q,e.piece);
      if(q.bad||e.complete&&finish(q,e.piece.t))return {bad:true};
      return {s:{id:s.id,n:e.next,q},complete:e.complete};
   });
 }
 function solve(ids,quiet=false){
   const key=stable([ids,quiet]);if(memo.has(key))return memo.get(key);
   const initial=ids.flatMap(id=>m.scopes.get(id).native.start().map(n=>({s:{id,n,q:openResidual()}})));
   const r=close(initial);let outcome={won:false,count:0};
   if(!r.bad){
     require(!r.good&&r.next.size===1&&r.next.has('start'),'no single original entry grant','evidence-placement-unresolved');
     const allowed=quiet?m.choices.filter(a=>!isDiagnostic(m,a)):m.choices;
     outcome=solveKnowledge(r.next.get('start'),allowed,(s,a)=>close(advance(s,a)),tick);
   }
   memo.set(key,outcome);return outcome;
 }
 return {solve};
}
function demand(m,A,scope,tick){
 const subsets=[];
 for(let n=1;n<(1<<scope.length);n++){
   tick();subsets.push(scope.filter((_,i)=>n&(1<<i)));
 }
 subsets.sort((a,b)=>a.length-b.length);
 const conflicts=[];
 for(const C of subsets){
    tick();
    if(conflicts.some(D=>D.every(x=>C.includes(x))))continue;
    if(!A.solve(C).won)conflicts.push(C);
 }
 const queries=m.job.offers.flatMap(o=>{
   const cell=id=>stable(o.axes.map(k=>m.scopes.get(id).values[k]));
   return conflicts.every(C=>new Set(C.map(cell)).size>1)?[offerTicket(m,o)]:[];
 }).sort((a,b)=>a.axes.length-b.axes.length||a.id.localeCompare(b.id));
 return {conflicts,queries};
}
// Quiet then native is a stated cost preference, not a claim of global
// information-cost optimization. The certificates never enter the policy
// only the deployment scope under which it is checked.
export function placeEvidence(job,{evidence=null,budget,checkBudget=budget}={}){
 return checked(()=>{
   const m=readFamily(job),tick=meter(budget??1_000_000),A=analysis(m,tick);
   const scope=evidence===null?m.original:checkReduction(m,evidence);
   const quiet=A.solve(scope,true),r=quiet.won?quiet:A.solve(scope);
   if(r.won){
      const program={format:PROGRAM,role:'client',initial:0,rows:r.rows};
      const original=checkOriginalPlacement(job,program,{evidence,budget:checkBudget});
      if(original.status!=='original-placement-verified')return {status:'placement-candidate-not-certified',original};
      return {status:'placement-compiled',method:evidence!==null?
        quiet.won?'qualified-compile-scope':'qualified-compile-scope-plus-native-diagnostic':
        quiet.won?'no-new-evidence':'native-diagnostic',
        scope,original,knowledgeStates:r.count,artifact:{program,evidence,manifest:manifest(job,program,evidence)}};
   }
   const d=demand(m,A,scope,tick);
   return {status:d.queries.length?'compile-evidence-demand':'no-advertised-query-covers-exact-native-failure',
      ...d,scope,nativeCannotMeetSpecification:true};
 });
}
