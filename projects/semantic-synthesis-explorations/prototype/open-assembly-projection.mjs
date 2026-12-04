import {createHash} from 'node:crypto';
import {checkOpenAssembly,openAssemblyProofModel} from './open-assembly.mjs';

const format='open-assembly-projection/v1';
const json=JSON.stringify,clone=structuredClone;
const rec=x=>x!==null&&typeof x==='object'&&!Array.isArray(x);
const exact=(x,keys)=>rec(x)&&Object.keys(x).length===keys.length&&keys.every(k=>Object.hasOwn(x,k));
const nat=x=>Number.isSafeInteger(x)&&x>=0;
const demand=(b,reason)=>{if(!b)throw Error(reason);};
const limit=reason=>{throw Object.assign(Error(reason),{budget:true});};
const seal=(job,image)=>createHash('sha256').update(json([job,image])).digest('hex');
const unresolved=(reason,detail)=>({status:'projection-unresolved',reason,...(detail?{detail}:{})});

function interpretation(job,image,scopes,{maxCarrier=50000,maxWork=2000000}={}){
 demand(nat(maxCarrier)&&maxCarrier&&nat(maxWork)&&maxWork,'positive carrier and work budgets required');
 const m=openAssemblyProofModel(job,image),w=m.job.worldDescription;
 let work=0;
 const charge=()=>{if(++work>maxWork)limit('projection work budget exhausted');};
 const fields=Object.keys(w.cells).sort();
 // A queue is an ordered, jointly chosen batch at each possible age. We
 // never turn a batch into independent recipient-wise nondeterminism.
 const batches=new Map([['[]',[]]]);
 for(const rows of m.pendingBatches.values())for(const alts of rows.values())for(const batch of alts){
   charge();batches.set(json(batch),batch);
 }
 let queues=[[]];
 for(let age=m.maxDelay-1;age>=0;age--){
   const residuals=new Map(),next=new Map();
   for(const batch of batches.values()){
     charge();
     const survivors=batch.filter(x=>x.delay>age).map(x=>({...x,delay:x.delay-age}));
     residuals.set(json(survivors),survivors);
   }
   for(const q of queues)for(const r of residuals.values()){
     charge();const pending=[...q,...r];next.set(json(pending),pending);
     if(next.size>maxCarrier)limit('projection carrier budget exhausted (pending queues)');
   }
   queues=[...next.values()];
 }
 const dimensions=[
   ...fields.map(name=>({name:'plant:'+name,values:w.sorts[w.cells[name]],get:c=>c.x[name]})),
   {name:'protocol',values:m.protocol.map((_,i)=>i),get:c=>c.q},
   ...m.ids.map((id,i)=>({name:'memory:'+id,values:m.programs[i].rows.map((_,p)=>p),get:c=>c.pcs[i]})),
   {name:'pending',values:queues,get:c=>c.pending},
 ];
 const byName=new Map(dimensions.map(d=>[d.name,d]));
 demand(Array.isArray(scopes)&&scopes.length>0&&scopes.every(s=>Array.isArray(s)&&
   new Set(s).size===s.length&&s.every(k=>byName.has(k))),'declared projection scopes use only proof coordinates');
 const predicates=scopes.map(s=>c=>json(s.map(k=>byName.get(k).get(c))));
 let card=1,rows=[[]];
 for(const d of dimensions){
   card*=d.values.length;
   if(card>maxCarrier)limit('projection carrier budget exhausted (configuration product)');
   rows=rows.flatMap(r=>d.values.map(v=>{charge();return [...r,v];}));
 }
 const cs=rows.map(r=>({x:Object.fromEntries(fields.map((k,i)=>[k,r[i]])),q:r[fields.length],
   pcs:r.slice(fields.length+1,-1),pending:r.at(-1)}));
 const idOf=new Map(cs.map((c,i)=>[m.key(c),i]));
 demand(idOf.size===cs.length,'carrier construction has duplicate native points');
 const id=c=>{
   const i=idOf.get(m.key(c));
   demand(i!==undefined,'original authored transition left the proof carrier');return i;
 };
 const roots=new Set(m.initial.map(id));
 function inspect(i){
   charge();const c=cs[i];
   if(!m.invariant(c.x))return {bad:'cut invariant violated'};
   if(m.terminal(c))return m.accept(c.x)?{next:[]}:{bad:'terminal assertion violated'};
   const next=new Set();
   for(const move of m.moves(c)){
     charge();const step=m.step(c,move);
     if(step.unresolved)return {unresolved:step.unresolved};
     if(step.error)return {bad:step.error};
     for(const e of step.edges){charge();next.add(id(e.to));}
   }
   return next.size?{next:[...next]}:{bad:'nonterminal scheduling or pending-report deadlock'};
 }
 return {cs,roots,inspect,predicates,charge,carrier:cs.length,
   describe:i=>clone(cs[i]),header:{format,seal:seal(m.job,image),scopes:clone(scopes)}};
}

function generateProjectionCertificate(job,image,scopes,options){
 try{
   const a=interpretation(job,image,scopes,options),queue=[],entries=new Map();
   const facts=a.predicates.map(()=>new Map());
   const add=(i,why)=>{
     if(entries.has(i))return;
     entries.set(i,{state:i,...why});queue.push(i);
     facts.forEach((f,k)=>{const v=a.predicates[k](a.cs[i]);if(!f.has(v))f.set(v,i);});
   };
   for(const i of a.roots)add(i,{rule:'initial'});
   function failure(i,bad){
     const slice=new Set(),todo=[i];
     while(todo.length){
       const j=todo.pop();if(slice.has(j))continue;slice.add(j);
       const e=entries.get(j);
       if(e.rule==='step')todo.push(e.from);
       else if(e.rule==='join')for(const k of e.facts)todo.push(k);
     }
     return {status:'projection-obstruction-generated',certificate:{...a.header,type:'least-obstruction',
       bad:i,reason:bad,derivation:queue.filter(j=>slice.has(j)).map(j=>entries.get(j))},carrier:a.carrier};
   }
   let at=0;
   while(true){
     while(at<queue.length){
       const i=queue[at++],r=a.inspect(i);
       if(r.bad)return failure(i,r.bad);
       if(r.unresolved)return unresolved('native law unresolved on the selected abstract region',{reason:r.unresolved,point:a.describe(i)});
       for(const j of r.next)add(j,{rule:'step',from:i});
     }
     // Projection closure by predicates, not independent local executions.
     // A manufactured point cites one earlier fact per declared scope.
     for(let i=0;i<a.cs.length;i++){
       a.charge();if(entries.has(i))continue;
       const from=facts.map((f,k)=>f.get(a.predicates[k](a.cs[i])));
       if(from.every(j=>j!==undefined))add(i,{rule:'join',facts:from});
     }
     if(at===queue.length)break;
   }
   return {status:'projection-invariant-generated',carrier:a.carrier,region:queue.length,
     certificate:{...a.header,type:'invariant',factors:facts.map(f=>[...f.keys()].sort().map(s=>JSON.parse(s)))}};
 }catch(e){return unresolved(e.message);}
}

function replayProjectionCertificate(job,image,scopes,certificate,options){
 try{
   const a=interpretation(job,image,scopes,options),c=clone(certificate);
   const base=['format','seal','scopes','type'];
   const invalid=reason=>({status:'projection-certificate-invalid',reason});
   if(!rec(c)||c.format!==format||c.seal!==a.header.seal||json(c.scopes)!==json(a.header.scopes))
     return invalid('certificate source, image or proof scopes differ');
   if(c.type==='invariant'){
     if(!exact(c,[...base,'factors'])||!Array.isArray(c.factors)||c.factors.length!==a.predicates.length)
       return invalid('invalid factor cover');
     if(!c.factors.every((f,i)=>Array.isArray(f)&&f.every(t=>Array.isArray(t)&&t.length===scopes[i].length)))
       return invalid('invalid factor table');
     const factors=c.factors.map(f=>new Set(f.map(t=>json(t))));
     // Intentionally not a call to abstract saturation. Verify the alleged
     // certificate directly against all original states in its concretization.
     const region=new Set();
     for(let i=0;i<a.cs.length;i++){
       a.charge();if(factors.every((f,k)=>f.has(a.predicates[k](a.cs[i]))))region.add(i);
     }
     for(const i of a.roots)if(!region.has(i))return invalid('invariant misses an original initial point');
     for(const i of region){
       const r=a.inspect(i);
       if(r.unresolved)return unresolved('native law unresolved on certificate region',{reason:r.unresolved,point:a.describe(i)});
       if(r.bad)return invalid(r.bad);
       if(r.next.some(j=>!region.has(j)))return invalid('invariant is not closed under original step');
     }
     return {status:'projection-invariant-verified',region:region.size,carrier:a.carrier,
       guarantee:'cut/terminal safety and finite protocol faults only; no liveness or terminal observability'};
   }
   if(c.type!=='least-obstruction'||!exact(c,[...base,'bad','reason','derivation'])||!Array.isArray(c.derivation))
     return invalid('invalid obstruction certificate');
   const seen=new Set(),transitions=new Map(),index=i=>nat(i)&&i<a.cs.length;
   for(const n of c.derivation){
     a.charge();
     if(!rec(n)||!index(n.state)||seen.has(n.state))return invalid('invalid or duplicate derivation state');
     if(n.rule==='initial'){
       if(!exact(n,['rule','state'])||!a.roots.has(n.state))return invalid('noninitial derivation root');
     }else if(n.rule==='step'){
       if(!exact(n,['rule','state','from'])||!seen.has(n.from))return invalid('step without earlier premise');
       if(!transitions.has(n.from))transitions.set(n.from,a.inspect(n.from));
       const r=transitions.get(n.from);
       if(r.unresolved)return unresolved(r.unresolved);
       if(!r.next?.includes(n.state))return invalid('step not admitted by original law');
     }else if(n.rule==='join'){
       if(!exact(n,['rule','state','facts'])||!Array.isArray(n.facts)||n.facts.length!==a.predicates.length||
         !n.facts.every((j,k)=>seen.has(j)&&a.predicates[k](a.cs[j])===a.predicates[k](a.cs[n.state])))
         return invalid('join lacks an earlier fact on a declared scope');
     }else return invalid('unknown derivation rule');
     seen.add(n.state);
   }
   if(!index(c.bad)||!seen.has(c.bad))return invalid('bad point was not derived');
   const r=a.inspect(c.bad);
   if(r.unresolved)return unresolved(r.unresolved);
   if(!r.bad||r.bad!==c.reason)return invalid('derived point is not bad as claimed');
   return {status:'projection-obstruction-verified',reason:r.bad,point:a.describe(c.bad),steps:seen.size,
     guarantee:'no inductive invariant expressed by these scopes; reachability of this point is not asserted'};
 }catch(e){return unresolved(e.message);}
}

function classifyProjectionObstruction(job,image,scopes,certificate,options){
 const proof=replayProjectionCertificate(job,image,scopes,certificate,options);
 if(proof.status!=='projection-obstruction-verified')return {status:'projection-classification-not-established',proof};
 const native=checkOpenAssembly(job,image,options);
 if(native.status==='verified-open-assembly')return {status:'proof-scope-inadequate',proof,native};
 if(native.status==='open-assembly-rejected')return {status:'fixed-assembly-refuted',proof,native};
 return {status:'projection-obstruction-exact-unresolved',proof,native};
}
export {generateProjectionCertificate,replayProjectionCertificate,classifyProjectionObstruction};
