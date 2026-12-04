// Direct semantics: quantify over trigger occurrences in the original
// physical tape. No generated residual, solver, tables or retained deadline
// state is consulted. This file also drives the original authored host.
import {show,counted,Budget,Unsupported} from '../interruptible-hybrid/source.mjs';
import {readJob,digest,stable,PROGRAM} from './native-tape.mjs';
import {interpretTape} from './occurrences.mjs';
export {interpretTape} from './occurrences.mjs';

export const own=(x,k)=>Object.hasOwn(x,k);
export const need=(b,s)=>{if(!b)throw new TypeError(s);};
export const same=(x,y)=>stable(x)===stable(y);
export const ARTIFACT='checked-timed-response-image/v1';
export const stamp=(job,program)=>({format:ARTIFACT,source:digest(job),image:digest(program)});
export const scoped=(f,invalid='invalid-temporal-source')=>{
 try{return f();} catch(e){
  if(e instanceof Budget)return {status:'timed-obligations-unresolved',reason:e.message};
  if(e instanceof Unsupported)return {status:'unsupported-temporal-interpretation',reason:e.message};
  if(e instanceof TypeError||e?.constructor===Error)return {status:invalid,reason:e.message};
  throw e;
 }
};
const fields=(x,ks)=>x&&typeof x==='object'&&!Array.isArray(x)&&Object.keys(x).sort().join()===ks;
function verifyRows(m,p){
 const index=i=>Number.isSafeInteger(i)&&i>=0&&i<p.rows.length;
 need(fields(p,'format,initial,role,rows')&&p.format===PROGRAM&&p.role==='client'&&
   Array.isArray(p.rows)&&p.rows.length>0&&Object.keys(p.rows).length===p.rows.length&&index(p.initial),
   'malformed emitted temporal controller');
 for(const r of p.rows)need(fields(r,'act,on')&&m.choices.some(x=>same(x,r.act))&&r.on&&
   typeof r.on==='object'&&!Array.isArray(r.on)&&Object.values(r.on).every(index),'malformed temporal instruction');
}
function follow(m,p,n,pc){
 const instr=p.rows[pc],a=n.wake==='client'?instr.act:null;
 return m.original(n,a).map(e=>{
   if(e.bad||e.complete||e.next.wake!=='client'||e.next.view===null)return {...e,pc};
   return own(instr.on,e.next.view)?{...e,pc:instr.on[e.next.view]}:
       {bad:'missing actual delivered branch',at:show(e.piece.t),kind:'deliver'};
 });
}
const traceRows=tape=>tape.map(p=>({at:show(p.t),atom:p.atom,pre:p.l.map(show),post:p.r.map(show)}));
function rejection(checked,tape){
 return {status:'original-temporal-rejected',reason:checked.witness.reason,witness:checked.witness,trace:traceRows(tape)};
}
function nativeViolation(e,tape){
 return {status:'original-native-rejected',reason:e.bad,trace:traceRows(tape),at:e.at};
}
function check(m,p,tick,includeTemporalTapes){
 verifyRows(m,p);
 const work=m.start().map(n=>({n,pc:p.initial,tape:[]}));
 let prefixes=0,terminals=0;
 const tapes=includeTemporalTapes?[]:null;
 while(work.length){
   tick();++prefixes;
   const {n,pc,tape}=work.pop();
   for(const e of follow(m,p,n,pc)){
     tick();
     if(e.bad)return nativeViolation(e,tape);
     const path=[...tape,e.piece];
     if(e.complete){
        ++terminals;const checked=interpretTape(m.R,path,true,tick);
        if(checked.status!=='satisfied')return rejection(checked,path);
        if(tapes)tapes.push(path);
     }else work.push({n:e.next,pc:e.pc,tape:path});
   }
 }
 need(terminals>0,'no original complete execution was proved');
 return {status:'original-temporal-verified',prefixes,terminals,
    ...(tapes?{qualifiedTemporalTapes:{clauses:m.R,width:m.j.initial[0].x.length,tapes}}:{})};
}
export function checkTemporalOriginal(job,program,{budget=1_000_000,includeTemporalTapes=false}={}){
 return scoped(()=>check(readJob(job),program,counted(budget).tick,includeTemporalTapes===true),'original-temporal-invalid-input');
}
export function checkTemporal(job,artifact,options){
 return scoped(()=>{
   need(artifact?.program&&same(artifact.manifest,stamp(job,artifact.program)),'stale original scope or changed image');
   return checkTemporalOriginal(job,artifact.program,options);
 },'original-temporal-invalid-evidence');
}
export function runTemporal(job,artifact,options={}){
 const checked=checkTemporal(job,artifact,options);
 if(checked.status!=='original-temporal-verified')return {status:'refused-before-dispatch',checked};
 return scoped(()=>{
   const m=readJob(job),p=artifact.program,tick=counted(options.budget??1_000_000).tick;
   const schedule=options.schedule??[];
   need(Array.isArray(schedule)&&schedule.every(i=>Number.isSafeInteger(i)&&i>=0),'invalid reference choice list');
   let i=0,pc=p.initial;const tape=[];
   function take(xs){const e=xs[xs.length===1?0:schedule[i++]??0];need(e,'choice outside original support');return e;}
   let n=take(m.start());
   for(;;){
     tick();const e=take(follow(m,p,n,pc));
     need(!e.bad,'unexpected original refusal after gate');
     tape.push(e.piece);
     if(e.complete)return {status:'native-temporal-completed',trace:traceRows(tape)};
     n=e.next;pc=e.pc;
   }
 },'invalid-reference-timed-run');
}
// Simpler comparator, intentionally not an implementation of the knowledge
// game: enumerate causal trees, retain complete world histories and scan the
// source assertions directly. Incomplete searches never refute feasibility.
export function directTemporalFeasibility(job,{budget=1_000_000}={}){
 return scoped(()=>{
   const m=readJob(job),tick=counted(budget).tick;let tries=0;
   function closure(tails){
     const groups=new Map();let complete=false;
     function add(t,k){
       if(!groups.has(k))groups.set(k,[]);
       groups.get(k).push(t);
     }
     while(tails.length){
       tick();const e=tails.pop();
       if(e.bad)return null;
       const r=interpretTape(m.R,e.tape,e.complete,tick);
       if(r.status==='bad-prefix')return null;
       if(e.complete){complete=true;continue;}
       if(e.n.wake==='client')add(e,m.external(e.n));
       else for(const x of m.original(e.n))tails.push(x.bad?x:
         {...x,n:x.next,tape:[...e.tape,x.piece]});
     }
     return {complete,groups};
   }
   function wins({complete,groups}){
     return (complete||groups.size>0)&&[...groups.values()].every(hs=>m.choices.some(act=>{
       tick();++tries;
       const next=closure(hs.flatMap(h=>m.original(h.n,act).map(e=>e.bad?e:
          {...e,n:e.next,tape:[...h.tape,e.piece]})));
       return next!==null&&wins(next);
     }));
   }
   const root=closure(m.start().map(n=>({n,tape:[],complete:false})));
   return {status:'direct-original-timed-comparison',winning:root!==null&&wins(root),tries};
 });
}
