import {createHash} from "node:crypto";
import {checkOpenAssembly,installOpenAssembly,openAssemblyProofModel} from "./open-assembly.mjs";
import {elaborateWorldTables} from "./world-tables.mjs";
import {synthesizeOpenAssembly,checkOpenAssemblySketchMembership} from "./open-assembly-synthesis.mjs";

const kind="passive-observation-design",format="passive-observation-design/image/v1";
const rec=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
const exact=(x,k)=>rec(x)&&Object.keys(x).length===k.length&&k.every(s=>Object.hasOwn(x,s));
const nat=x=>Number.isSafeInteger(x)&&x>=0;
const name=x=>typeof x==="string"&&x.length>0;
const unique=xs=>new Set(xs).size===xs.length;
const clone=structuredClone,json=JSON.stringify;
const hash=x=>createHash("sha256").update(json(x)).digest("hex");
const need=(b,reason)=>{if(!b)throw Error(reason);};
const unresolved=(reason,more={})=>({status:"observation-design-unresolved",reason,...more});
const guard=f=>{try{return f();}catch(e){return unresolved(e.message);}};
const dominates=(a,b)=>a.every((v,i)=>v<=b[i])&&a.some((v,i)=>v<b[i]);

function source(raw){
 const s=clone(raw);
 need(exact(s,["kind","assembly","sketch","family"])&&s.kind===kind&&s.assembly?.kind==="open-controller-assembly",
   "expected authored passive observation family and open assembly");
 const a=s.assembly,t=a.target,f=s.family;
 need(Array.isArray(t?.actors)&&t.actors.length>0&&t.actors.every(x=>name(x?.id))&&unique(t.actors.map(x=>x.id))&&
   rec(t.delivery)&&Array.isArray(a.initial),"expected an original native addressed delivery law");
 const ids=new Set(t.actors.map(x=>x.id));
 const alph=new Map([...ids].map(i=>[i,new Set()])),possiblePickup=new Map([...ids].map(i=>[i,new Set()]));
 for(const [i,actor] of t.actors.entries())for(const x of a.initial){
   need(Array.isArray(x?.delivered?.[i])&&x.delivered[i].every(r=>typeof r==="string"),"invalid initial report alphabet");
   for(const l of x.delivered[i])alph.get(actor.id).add(l);
 }
 for(const rows of Object.values(t.delivery)){
   need(Array.isArray(rows),"invalid native delivery rows");
   for(const row of rows){
     need(exact(row,["raw","alternatives"])&&Array.isArray(row.alternatives),"invalid native delivery alternatives");
     for(const ms of row.alternatives){
       need(Array.isArray(ms),"expected ordered native packet batch");
       for(const m of ms){
         need(exact(m,["actor","report","delay"])&&ids.has(m.actor)&&typeof m.report==="string"&&nat(m.delay)&&m.delay<=4096,
           "invalid original addressed packet");
         alph.get(m.actor).add(m.report);possiblePickup.get(m.actor).add(m.report);
       }
     }
   }
 }
 need(exact(f,["contract","capacities","modules"])&&f.contract==="passive-copy-at-completed-cuts"&&
   rec(f.capacities)&&Object.values(f.capacities).every(x=>nat(x)&&x<=1000000000)&&
   Array.isArray(f.modules)&&f.modules.length<=96,"expected authored passive modules and bounded resource capacities");
 const resources=Object.keys(f.capacities).sort(),caps=resources.map(r=>f.capacities[r]);
 need(unique(f.modules.map(m=>m?.name)),"distinct routing modules required");
 const modules=f.modules.map(m=>{
   need(exact(m,["name","pickup","options"])&&name(m.name)&&ids.has(m.pickup)&&Array.isArray(m.options)&&
     m.options.length>0&&m.options.length<=128&&unique(m.options.map(x=>x?.name)),"invalid authored routing module");
   return {...m,options:m.options.map(o=>{
     need(exact(o,["name","route","use"])&&name(o.name)&&exact(o.use,resources)&&
       Object.values(o.use).every(v=>nat(v)&&v<=1000000000),"invalid option and resource vector");
     if(o.route!==null){
       const r=o.route;
       need(exact(r,["to","labels","delay"])&&ids.has(r.to)&&r.to!==m.pickup&&nat(r.delay)&&r.delay<=4096&&
         Array.isArray(r.labels)&&r.labels.length>0&&unique(r.labels)&&r.labels.every(l=>possiblePickup.get(m.pickup).has(l)),
         "route must copy only originally emitted addressed packets to its authored recipient");
       for(const l of r.labels)alph.get(r.to).add(l);
     }
     return {...o,cost:resources.map(r=>o.use[r])};
   })};
 });
 const k=s.sketch;
 need(exact(k,["kind","actors"])&&k.kind==="open-local-sketch/v1"&&exact(k.actors,[...ids]),
   "one local sketch per original actor required");
 for(const [id,p] of Object.entries(k.actors)){
   need(Array.isArray(p?.rows)&&p.rows.every(r=>rec(r?.reports)&&
     Object.keys(r.reports).every(l=>alph.get(id).has(l))),"sketch refers to a report outside the supplied family");
 }
 return {s,a,modules,resources,caps};
}
function materialize(base,pick){
 need(exact(pick,base.modules.map(m=>m.name)),"one declared choice per routing module required");
 const cost=base.caps.map(()=>0),routes=[];
 for(const m of base.modules){
   const o=m.options.find(o=>o.name===pick[m.name]);
   need(o,"unknown native routing choice");
   o.cost.forEach((v,i)=>cost[i]+=v);
   if(o.route)routes.push({from:m.pickup,...o.route,labels:new Set(o.route.labels)});
 }
 need(cost.every((v,i)=>v<=base.caps[i]),"routing selection exceeds author-supplied capacities");
 const job=clone(base.a),sketch=clone(base.s.sketch);
 for(const rows of Object.values(job.target.delivery))for(const row of rows)row.alternatives=row.alternatives.map(ms=>{
   // One original batch is selected exactly as before. Copies only read
   // that original batch, never another module's newly appended messages.
   const next=ms.slice();
   for(const m of ms)for(const r of routes)if(m.actor===r.from&&r.labels.has(m.report)){
     const delay=m.delay+r.delay;need(delay<=4096,"selected composed delay exceeds native support profile");
     next.push({actor:r.to,report:m.report,delay});
   }
   need(next.length<=256,"selected joint batch exceeds native support profile");
   return next;
 });
 const alphabet=new Map(job.target.actors.map(({id})=>[id,new Set()]));
 for(const x of job.initial)x.delivered.forEach((ls,i)=>ls.forEach(l=>alphabet.get(job.target.actors[i].id).add(l)));
 for(const rows of Object.values(job.target.delivery))for(const row of rows)for(const ms of row.alternatives)
   for(const m of ms)alphabet.get(m.actor).add(m.report);
 // A row constraint on a physically absent letter has no enabled use.
 // No constraint on a present letter, command or finality is weakened.
 for(const [id,p] of Object.entries(sketch.actors))for(const r of p.rows)
   r.reports=Object.fromEntries(Object.entries(r.reports).filter(([l])=>alphabet.get(id).has(l)));
 return {job,sketch,cost,delivery:hash(job.target.delivery)};
}
function certificate(base,pick,entry,image){
 return {format,source:hash(base.s),pick:clone(pick),delivery:entry.delivery,
   cost:Object.fromEntries(base.resources.map((r,i)=>[r,entry.cost[i]])),image,imageDigest:hash(image)};
}
function gate(base,a,options){
 if(!exact(a,["format","source","pick","delivery","cost","image","imageDigest"])||a.format!==format)
   return {status:"invalid-observation-design-image"};
 if(a.source!==hash(base.s))return {status:"stale-observation-family"};
 if(a.imageDigest!==hash(a.image))return {status:"stale-observation-design-image"};
 const e=materialize(base,a.pick);
 if(e.delivery!==a.delivery||json(a.cost)!==json(Object.fromEntries(base.resources.map((r,i)=>[r,e.cost[i]]))))
   return {status:"invalid-observation-design-binding"};
 const membership=checkOpenAssemblySketchMembership(e.job,e.sketch,a.image,options);
 if(membership.status!=="open-assembly-image-in-sketch")return membership;
 const native=checkOpenAssembly(e.job,a.image,options);
 if(native.status==="open-assembly-rejected")return {status:"observation-design-native-refuted",native};
 if(native.status!=="verified-open-assembly")return unresolved("routed native semantic check",{native});
 const machine=installOpenAssembly(e.job,a.image,{maxStates:options?.maxStates,maxObservationPairs:options?.maxObservationPairs});
 if(machine.status!=="ready")return {status:"observation-design-install-unresolved",native,check:machine};
 return {status:"verified-observation-design",native,observability:machine.observability,machine,entry:e};
}
function checkObservationDesign(raw,artifact,options){
 return guard(()=>{const {machine:_m,entry:_e,...r}=gate(source(raw),clone(artifact),options);return r;});
}
function installObservationDesign(raw,artifact,options){
 return guard(()=>{const r=gate(source(raw),clone(artifact),options);
   return r.status==="verified-observation-design"?r.machine:r;});
}

function effectRelaxation(base,maxStates){
 const j=base.a;
 if(j.specification?.completion!=="sure")return {status:"effect-diagnostic-unresolved",reason:"a successful finite completion must be required"};
 try{
   need(nat(maxStates)&&maxStates>0,"positive effect diagnostic budget required");
   // Use the original structural and assertion parser; dummy rows are
   // deliberately not used to restrict effect choices in this projection.
   const dummy={kind:"local-controller-assembly/v1",actors:Object.fromEntries(j.target.actors.map((a,i)=>{
     const ls=new Set(j.initial.flatMap(z=>z.delivered[i]));
     return [a.id,{start:0,rows:[{command:null,after:null,final:false,on:Object.fromEntries([...ls].map(l=>[l,0]))}]}];
   }))};
   const m=openAssemblyProofModel(j,dummy),w=elaborateWorldTables(j.worldDescription);
   if(w.status!=="checked")return {status:"effect-diagnostic-unresolved",reason:"native effect interpretation unavailable"};
   const q=[],seen=new Set(),put=(x,h)=>{
     const k=m.key({x,q:h,pcs:[],pending:[]});
     if(!seen.has(k)){need(seen.size<maxStates,"effect reachability budget exhausted");seen.add(k);q.push({x,h});}
   };
   for(const init of m.initial)put(init.x,init.q);
   for(const {x,h} of q){
     if(m.accept(x))return {status:"effect-path-possible-in-relaxation",
       scope:"not an implementability or information-bottleneck judgment"};
     const p=m.protocol[h],moves=[...p.events.values()];
     for(const [actor,next] of p.grants)for(const op of m.ports.get(actor).keys())moves.push({op,next});
     for(const {op,next} of moves){
       const outs=w.world.kernels[op](x);
       for(const o of outs??[])put(o.x,next);
     }
   }
   return {status:"no-authorized-effect-path",states:seen.size,
     scope:"original world and grants, sure completion, even with readiness, observation, memory, pending and safety restrictions erased"};
 }catch(e){return {status:"effect-diagnostic-unresolved",reason:e.message};}
}
function diagnoseObservationDesign(raw,{maxEffectStates=50000}={}){
 return guard(()=>effectRelaxation(source(raw),maxEffectStates));
}
function compileObservationDesign(raw,options={}){
 return guard(()=>{
   const base=source(raw),{maxDesignNodes=20000,maxPlanCalls=512,maxEffectStates=50000}=options;
   need(nat(maxDesignNodes)&&maxDesignNodes>0&&nat(maxPlanCalls)&&maxPlanCalls>0,"positive design search budgets required");
   const effect=effectRelaxation(base,maxEffectStates);
   const stats={nodes:0,leaves:0,planCalls:0,capacityPruned:0,dominatedPruned:0,unresolved:0,losses:0};
   if(effect.status==="no-authorized-effect-path")return {status:"observation-design-effect-obstruction",effect,front:[],stats};
   const cache=new Map(),front=[];let truncated=false,firstUnresolved;
   const suffix=Array.from({length:base.modules.length+1},()=>base.caps.map(()=>0));
   for(let i=base.modules.length-1;i>=0;i--)suffix[i]=suffix[i+1].map((v,j)=>v+Math.min(...base.modules[i].options.map(o=>o.cost[j])));
   const selection={};
   function opened(detail){stats.unresolved++;firstUnresolved??=detail;}
   function visit(i,v){
     if(truncated)return;
     if(stats.nodes>=maxDesignNodes){truncated=true;return;}
     stats.nodes++;
     const lower=v.map((x,j)=>x+suffix[i][j]);
     if(lower.some((x,j)=>x>base.caps[j])){stats.capacityPruned++;return;}
     if(front.some(o=>dominates(o.cost,lower))){stats.dominatedPruned++;return;}
     if(i<base.modules.length){
       const m=base.modules[i];
       for(const o of m.options){
         Object.defineProperty(selection,m.name,{value:o.name,configurable:true,enumerable:true});
         visit(i+1,v.map((x,j)=>x+o.cost[j]));
         if(truncated)break;
       }
       delete selection[m.name];return;
     }
     stats.leaves++;
     let e,r;
     try{
       e=materialize(base,selection);
       if(!cache.has(e.delivery)){
         if(stats.planCalls>=maxPlanCalls){truncated=true;return;}
         stats.planCalls++;
         cache.set(e.delivery,synthesizeOpenAssembly(e.job,e.sketch,options));
       }
       r=cache.get(e.delivery);
       if(r.status==="no-installable-policy-in-local-sketch"){stats.losses++;return;}
       if(r.status!=="open-assembly-synthesized"){opened(r);return;}
       const a=certificate(base,selection,e,r.image),accepted=gate(base,a,options);
       if(accepted.status!=="verified-observation-design"){opened(accepted.status);return;}
       for(let i=front.length-1;i>=0;i--)if(dominates(v,front[i].cost))front.splice(i,1);
       front.push({cost:v,artifact:a});
     }catch(e){opened(e.message);}
   }
   visit(0,base.caps.map(()=>0));
   const complete=!truncated&&!stats.unresolved;
   return {status:front.length?"observation-designs-certified":
     complete?"no-certified-observation-design-in-family":"observation-design-unresolved",
     frontier:complete?"exact-cost-front-for-declared-family-and-sketch":"partial-cost-front-of-confirmed-designs",
     front:front.map(x=>x.artifact),stats,effect,...(truncated?{truncated:true}:{}),...(firstUnresolved?{firstUnresolved}:{})};
 });
}

// Look for exact matched-prefix obstructions, not a global information
// order. Source branch order is common: routing adds messages inside each
// alternative, without changing native outcomes or the alternative count.
function compareObservationDesignPrefixes(raw,left,right,{maxEvidenceNodes=10000,...options}={}){
 return guard(()=>{
   const base=source(raw),L=clone(left),R=clone(right),a=gate(base,L,options),b=gate(base,R,options);
   if(a.status!=="verified-observation-design"||b.status!=="verified-observation-design")
     return unresolved("both compared images must be checked on their own routed targets",{left:a.status,right:b.status});
   need(nat(maxEvidenceNodes)&&maxEvidenceNodes>0,"positive causal evidence budget required");
   const A=openAssemblyProofModel(a.entry.job,L.image),B=openAssemblyProofModel(b.entry.job,R.image);
   const views=d=>d.map(ls=>ls.map(l=>["report",l]));
   const pairs=A.initial.map((x,i)=>({x,y:B.initial[i],u:views(x.initial),v:views(B.initial[i].initial),trace:[]}));
   const first=new Map(),second=new Map(),witnesses={};
   const sameNative=(x,y)=>A.key({...x,pcs:[],pending:[]})===B.key({...y,pcs:[],pending:[]});
   function test(table,direction,p,i,k,l){
     if(Object.hasOwn(witnesses,direction))return;
     const key=json([A.ids[i],p.trace.length,p.x.q,k]);
     const row={actor:A.ids[i],step:p.trace.length,protocolRow:p.x.q,sourceHistory:k,targetHistory:l,commonNativePrefix:p.trace};
     const prev=table.get(key);
     if(!prev)table.set(key,row);
     else if(json(prev.targetHistory)!==json(l))witnesses[direction]={first:prev,second:row};
   }
   const mv=m=>json([m.kind,m.name,m.op,m.next]);
   const extend=(h,m,d)=>h.map((ls,i)=>[...ls,...(m.actor===i?[["issue",m.op]]:[]),...d[i].map(l=>["report",l])]);
   let used=0,truncated=pairs.length>maxEvidenceNodes;
   for(let i=0;i<pairs.length&&i<maxEvidenceNodes;i++){
     used++;const p=pairs[i];
     need(sameNative(p.x,p.y),"paired comparison left the common native skeleton");
     if(A.terminal(p.x)||B.terminal(p.y))continue;
     const as=A.moves(p.x),bs=B.moves(p.y),byB=new Map(bs.map(m=>[mv(m),m]));
     const offeredB=new Set(bs.flatMap(m=>m.kind==="grant"?[m.actor]:[]));
     for(const m of as)if(m.kind==="grant"&&offeredB.has(m.actor)){
       test(first,"leftCannotDecodeRight",p,m.actor,p.u[m.actor],p.v[m.actor]);
       test(second,"rightCannotDecodeLeft",p,m.actor,p.v[m.actor],p.u[m.actor]);
     }
     if(Object.keys(witnesses).length===2)break;
     for(const sm of as){
       const tm=byB.get(mv(sm));if(!tm)continue;
       const ar=A.step(p.x,sm),br=B.step(p.y,tm);
       need(Array.isArray(ar.edges)&&Array.isArray(br.edges)&&ar.edges.length===br.edges.length,
         "paired comparison requires the same original branch alternatives");
       for(let k=0;k<ar.edges.length;k++){
         if(pairs.length>=maxEvidenceNodes){truncated=true;break;}
         const x=ar.edges[k],y=br.edges[k];
         pairs.push({x:x.to,y:y.to,u:extend(p.u,sm,x.delivered),v:extend(p.v,tm,y.delivered),
           trace:[...p.trace,{kind:sm.kind,name:sm.name,operation:sm.op,branch:k}]});
       }
     }
   }
   return {status:Object.keys(witnesses).length===2?"observation-incomparability-witnessed":"observation-comparison-not-established",
     scope:"exact private history reconstruction at decision-aligned paired native prefixes under the checked images",
     witnesses,used,truncated};
 });
}

export {compileObservationDesign,checkObservationDesign,installObservationDesign,diagnoseObservationDesign,compareObservationDesignPrefixes};
