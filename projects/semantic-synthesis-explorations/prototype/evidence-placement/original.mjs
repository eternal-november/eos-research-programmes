import {interpretTape} from '../temporal-obligations/original.mjs';
import {show} from '../interruptible-hybrid/source.mjs';
import {checkReduction,referenceRegion} from './law-evidence.mjs';
import {readFamily,checked,require,exact,own,meter,digest,same,PROGRAM} from './source.mjs';

const FORMAT='qualified-evidence-placement-image/v1';
export const manifest=(job,program,proof)=>({format:FORMAT,job:digest(job),image:digest(program),lawProof:digest(proof)});
const pieces=tape=>tape.map(s=>({at:show(s.t),...s.atom===null?{kind:'native-close'}:s.atom}));
function context(job,evidence){
 const m=readFamily(job);
 let accepted=m.original;
 if(evidence!==null){
   const qualified=checkReduction(m,evidence);
   accepted=referenceRegion(m,evidence.ticket,evidence.record);
   require(same(qualified,accepted),'original finite scope disagrees with certificate','unqualified-law-evidence');
 }
 return {m,accepted};
}
function valid(m,p){
 const idx=i=>Number.isSafeInteger(i)&&i>=0&&i<p.rows.length;
 require(exact(p,['format','role','initial','rows'])&&p.format===PROGRAM&&p.role==='client'&&
   Array.isArray(p.rows)&&p.rows.length===Object.keys(p.rows).length&&idx(p.initial),
   'malformed native executable','original-evidence-image-invalid');
 for(const r of p.rows)require(exact(r,['act','on'])&&m.choices.some(a=>same(a,r.act))&&r.on&&
     typeof r.on==='object'&&!Array.isArray(r.on)&&Object.values(r.on).every(idx),
     'invalid original native instruction','original-evidence-image-invalid');
}
function step(w,p,n,pc){
 const r=p.rows[pc],a=n.wake==='client'?r.act:null;
 return w.original(n,a).map(e=>{
   if(e.bad||e.complete||e.next.wake!=='client'||e.next.view===null)return {...e,pc};
   return own(r.on,e.next.view)?{...e,pc:r.on[e.next.view]}:
     {bad:'missing actual original target report branch',piece:e.piece};
 });
}
export function checkOriginalPlacement(job,p,{evidence=null,budget}={}){
 return checked(()=>{
   const {m,accepted}=context(job,evidence),tick=meter(budget??1_000_000);
   valid(m,p);
   const result={};let total=0;
   for(const model of accepted){
     const w=m.scopes.get(model).native,work=w.start().map(n=>({n,pc:p.initial,tape:[]}));
     let terminal=0;
     while(work.length){
       tick();const q=work.pop();
       for(const e of step(w,p,q.n,q.pc)){
          tick();const tape=e.piece?q.tape.concat(e.piece):q.tape;
          if(e.bad)return {status:'original-native-placement-rejected',model,reason:e.bad,trace:pieces(tape)};
          if(e.complete){
            const v=interpretTape(w.R,tape,true,tick);
            if(v.status!=='satisfied')return {status:'original-temporal-placement-rejected',model,witness:v.witness,trace:pieces(tape)};
            ++terminal;
          }else work.push({n:e.next,pc:e.pc,tape});
       }
     }
     require(terminal>0,'no original completed execution for an admitted completion','original-evidence-image-invalid');
     result[model]=terminal;total+=terminal;
   }
   return {status:'original-placement-verified',accepted,terminals:total,originalByModel:result};
 });
}
export function checkPlacement(job,artifact,options={}){
 return checked(()=>{
   require(artifact?.program&&same(artifact.manifest??null,manifest(job,artifact.program,artifact.evidence??null)),
     'stale subject, proof, original laws or installed image','stale-evidence-placement-artifact');
   return checkOriginalPlacement(job,artifact.program,{...options,evidence:artifact.evidence??null});
 });
}
export function runPlacement(job,artifact,model,options={}){
 const gate=checkPlacement(job,artifact,options);
 if(gate.status!=='original-placement-verified'||!gate.accepted.includes(model))
   return {status:'refused-before-native-dispatch',gate,modelInScope:gate.accepted?.includes(model)??false};
 return checked(()=>{
   const m=readFamily(job),w=m.scopes.get(model).native,tick=meter(options.budget),p=artifact.program;
   const schedule=options.schedule??[];let i=0;
   require(Array.isArray(schedule)&&schedule.every(x=>Number.isSafeInteger(x)&&x>=0),'bad native support choices');
   const take=xs=>{
     const v=xs[xs.length===1?0:schedule[i++]??0];
     require(v,'unsupported native schedule choice','invalid-evidence-reference-choice');return v;
   };
   let n=take(w.start()),pc=p.initial;const tape=[];
   for(;;){
      tick();const e=take(step(w,p,n,pc));require(!e.bad,'original execution left checked scope');
      tape.push(e.piece);
      if(e.complete)return {status:'native-placement-completed',trace:pieces(tape)};
      n=e.next;pc=e.pc;
   }
 });
}

// Flat causal policy-tree baseline independent of residual processing.
// All completion labels stay in the verifier population, never in a view.
export function compareOriginalPlacement(job,{evidence=null,budget,models}={}){
 return checked(()=>{
   const {m,accepted}=context(job,evidence),scope=models??accepted,tick=meter(budget??1_000_000);
   require(Array.isArray(scope)&&scope.length>0&&scope.every(x=>accepted.includes(x)),
     'comparison subset outside the checked original context');
   let tried=0;
   function close(tails){
     const nodes=new Map();let done=false;
     while(tails.length){
       tick();const s=tails.pop();
       if(s.bad)return null;
       const r=interpretTape(s.w.R,s.tape,s.complete,tick);
       if(r.status==='bad-prefix')return null;
       if(s.complete){done=true;continue;}
       if(s.n.wake==='client'){
         const k=s.w.external(s.n);
         if(!nodes.has(k))nodes.set(k,[]);
         nodes.get(k).push(s);
       }else for(const e of s.w.original(s.n))tails.push(e.bad?e:
           {w:s.w,n:e.next,tape:s.tape.concat(e.piece),complete:e.complete});
     }
     return {nodes,done};
   }
   function V({nodes,done}){
     return (done||nodes.size>0)&&[...nodes.values()].every(xs=>m.choices.some(a=>{
       tick();++tried;
       const next=close(xs.flatMap(s=>s.w.original(s.n,a).map(e=>e.bad?e:
         {w:s.w,n:e.next,tape:s.tape.concat(e.piece),complete:e.complete})));
       return next!==null&&V(next);
     }));
   }
   const root=close(scope.flatMap(model=>{
     const w=m.scopes.get(model).native;return w.start().map(n=>({w,n,tape:[],complete:false}));
   }));
   return {status:'direct-original-placement-comparison',scope,winning:root!==null&&V(root),tried};
 });
}
