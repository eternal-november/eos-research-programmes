// Exact open-network kernels are instantiated from wiring, then composed
// along supplied native work/transport ticks. Only the resulting callback
// is a controller cut. The private violation latch is analysis state.
import {compileController} from '../core.mjs';
import {elaborateWorldTables} from '../world-tables.mjs';
import {lowerFeedback} from '../guarded-causal-feedback/lowering.mjs';
import {rational,show} from '../rational.mjs';
import {readJob,checked,require,meter,clockedPiece} from './source.mjs';
import {checkOriginalArrangement,manifest} from './original.mjs';
import {openResidual,progress,finish} from '../temporal-obligations/residual.mjs';

export function makeComposed(m,options={}){
 const kernels=new Map(),tick=meter(options.budget??1_000_000);
 for(const [q,{base}] of m.layouts){
    const opt=lowerFeedback(base,options);
    require(opt.status==='derived-feedback-world',opt.reason??'guarded feedback lowering failed',opt.status);
    const A=elaborateWorldTables(opt.job.worldDescription);
    require(A.status==='checked',A.reason??'the underlying finite kernel did not check',A.status);
    kernels.set(q,A.world.kernels);
 }
 const factor=m.scale**BigInt(m.horizon);
 const T=m.temporal,w0=m.start.map(z=>({...z,w:z.w*factor,pending:[],violation:false,q:T?openResidual():null}));
 const note=(q,before,after,atom)=>{
   if(!T)return null;
   tick();return progress(T.clauses,q,clockedPiece(T,before,after,atom));
 };
 function operation(k,z){
   const spec=m.actions[k],before=z.x,stay=before.layout;
   if(!spec.from.includes(stay)||before.remaining<spec.charge||before.time+spec.ticks.length>m.horizon)return null;
   const paid={...before,remaining:before.remaining-spec.charge};
   let branches=[{x:paid,w:z.w,bad:z.violation||!m.safe(paid),raw:null,
      q:note(z.q,before,paid,{kind:'charged',action:k})}];
   for(const op of spec.ticks){
      branches=branches.flatMap(s=>kernels.get(stay)[op](s.x).flatMap(r=>{
          tick();if(r.n===0n)return [];
          const weight=s.w*r.n;require(weight%r.d===0n,'invalid exact physical-tick mass encoding');
          const x={...s.x,...r.x,time:s.x.time+1};
          return [{x,w:weight/r.d,bad:s.bad||!m.safe(x),raw:r.label,
            q:note(s.q,s.x,x,{kind:'physical-tick',action:k,operation:op})}];
      }));
   }
   return branches.map(s=>{
     const x={...s.x,layout:spec.to??stay},r=m.routes.get(k).get(s.raw);
     const buffers=r.report===null?z.pending:z.pending.concat({report:r.report,due:x.time+r.after});
     const delivered=buffers.filter(p=>p.due<=x.time);
     const seen=JSON.stringify(delivered.map(p=>p.report));
     let q=spec.to===null?s.q:note(s.q,s.x,x,{kind:'physical-rewire-commit',action:k,from:stay,to:x.layout});
     for(const p of delivered)q=note(q,x,x,{kind:'deliver',label:p.report});
     const violation=s.bad||!m.safe(x)||Boolean(q?.bad);
     return [seen,{...z,x:{...x,analysisUnsafe:violation},q,w:s.w,violation,pending:buffers.filter(p=>p.due>x.time)}];
   });
 }
 const ops=Object.fromEntries(Object.keys(m.actions).map(k=>[k,z=>operation(k,z)]));
 const doctrine={...m.doctrine,floors:m.doctrine.floors.map(w=>w*factor),
   ...(T?{acceptAtom:z=>finish(z.q,[BigInt(z.x.time),1n])===null}:{})};
 return {factor,input:{world:{ops},source:m.job.specification.procedure,initial:w0,doctrine,
   target:{ports:m.job.target.ports},semantics:'weighted',interpretation:'exact',
   // core's guard sees the private analysis coordinate, not the program.
   cutGuard:{assertion:'authored invariants at all original native cuts',holds:x=>!x.analysisUnsafe&&m.safe(x)}}};
}
export function compileArrangement(job,options={}){
 return checked(()=>{
    const m=readJob(job),{factor,input}=makeComposed(m,options);
    const plan=compileController(input);
    if(plan.status!=='emitted')return {...plan,domain:'exact bounded authorized reconfiguration'};
    const original=checkOriginalArrangement(job,plan.program,{budget:options.checkBudget??options.budget});
    if(original.status!=='original-arrangement-verified')return {status:'arrangement-candidate-not-certified',original};
    const score=plan.plan.value.map(w=>show(rational(w,factor)));
    if(JSON.stringify(score)!==JSON.stringify(original.value))
       return {status:'arrangement-candidate-not-certified',reason:'disagreeing original-law score',score,original};
    return {status:'arrangement-compiled',value:score,terminals:original.terminals,
       artifact:{manifest:manifest(job,plan.program),program:plan.program}};
 });
}
