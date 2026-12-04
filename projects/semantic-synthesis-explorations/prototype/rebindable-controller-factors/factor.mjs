// Logical lower decisions are reused, not native instructions or report
// paths from the old receipt. Backends are supplied static bindings, not
// oracle callbacks and not automatically trusted equivalences.
import {Budget,Unsupported,counted} from '../interruptible-hybrid/source.mjs';
import {need,exact,same,digest,stable,readBoundary,entries,menu,advance} from '../timed-open-capabilities/race.mjs';
import {synthesizeTimedProvider,certifyTimedProvider,checkTimedProvider} from '../timed-open-capabilities/capability.mjs';

const GRAPH='retained-provider-factor/v1', BINDING='bound-retained-provider/v1', PROGRAM='addressed-timed-handler/v1';
const own=(x,k)=>Object.hasOwn(x,k), idx=(i,n)=>Number.isSafeInteger(i)&&i>=0&&i<n;
const record=x=>x&&typeof x==='object'&&!Array.isArray(x);
const label=x=>typeof x==='string'&&x.length>0;
const empty=()=>Object.create(null);
const identity=n=>{const j=readBoundary(n);return {format:'timed-open-source/v1',native:n,boundary:n,retained:Array.from({length:j.size},(_,i)=>i)};};
const count=o=>counted(o?.budget??1_000_000).tick;
const fail=(status,reason,detail)=>Object.assign(Error(reason),{status,detail});
function protect(fn){
 try{return fn();}
 catch(e){
   const status=e instanceof Budget||e instanceof Unsupported?'retained-factor-unresolved':e.status??'retained-factor-evidence-rejected';
   return {status,reason:e.message,...(e.detail?{detail:e.detail}:{})};
 }
}
// Far-side output map realizes one symbolic intent as one actual native
// instruction. A multi-command adapter would need its own refinement.
function driver(native,target){
 const c=readBoundary(native);
 need(exact(target,['actions','observe'])&&record(target.actions)&&record(target.observe),'finite driver action/report bindings required');
 const ports=Object.entries(target.actions);
 const all=[...c.host.provider.start,...Object.values(c.host.provider.reports).flat()];
 need(ports.length&&ports.every(([k,a])=>label(k)&&all.some(v=>same(a,v)))&&
   new Set(ports.map(([,a])=>stable(a))).size===ports.length,'provider intent realizations must be native and distinct');
 need(Object.entries(target.observe).every(([k,s])=>label(k)&&label(s)&&c.owners.get(k)==='provider'),
   'observation projection names an unowned or nonexistent native report');
 const toLogical=view=>{
    const v=JSON.parse(view),[kind,k]=v;
    if(!Array.isArray(v)||v.length!==3||kind!=='report'||!own(target.observe,k))
       throw fail('retained-factor-causal-gap','no authorized projection for an actually delivered provider view',{view});
    return target.observe[k];
 };
 return {c,ports,toLogical,scope:digest([native,target])};
}
function checkedGraph(f){
 need(exact(f,['format','start','rows'])&&f.format===GRAPH&&Array.isArray(f.rows)&&f.rows.length>0&&idx(f.start,f.rows.length),
   'invalid retained provider factor');
 for(const r of f.rows)need(exact(r,['intent','on'])&&label(r.intent)&&record(r.on)&&
     Object.entries(r.on).every(([k,i])=>label(k)&&idx(i,f.rows.length)),'invalid intent or logical continuation');
}
function extract(program,d){
 const logical=a=>{
   const i=d.ports.find(([_,b])=>same(a,b));
   need(i,'old emitted action has no qualified logical intent');
   return i[0];
 };
 need(program.format===PROGRAM&&program.role==='provider','reference provider image required');
 const graph={format:GRAPH,start:program.initial,rows:program.rows.map(r=>{
   const on=empty();
   for(const [actual,i] of Object.entries(r.on)){
      const k=d.toLogical(actual);
      if(own(on,k)&&on[k]!==i)throw fail('retained-factor-causal-gap','reference choices do not factor through logical report projection',{actual});
      on[k]=i;
   }
   return {intent:logical(r.act),on};
 })};
 checkedGraph(graph);return graph;
}

export function synthesizeReferenceFactor(native,target,options){
 return protect(()=>{
   const d=driver(native,target),o=synthesizeTimedProvider(identity(native),options);
   if(o.status!=='timed-provider-synthesized')return o;
   const graph=extract(o.artifact.program,d);
   return {status:'reference-factor-synthesized',graph,reference:o.artifact,scope:d.scope};
 });
}
export function checkReferenceFactor(native,target,value,options){
 return protect(()=>{
   const d=driver(native,target);
   need(value.scope===d.scope,'reference target outside qualified factor scope');
   const q=checkTimedProvider(identity(native),value.reference,options);
   if(q.status!=='timed-provider-checked')return q;
   need(same(extract(value.reference.program,d),value.graph),'factor differs from the checked reference graph');
   return {status:'reference-factor-checked',scope:d.scope,graph:digest(value.graph)};
 });
}

function assemble(f,native,target,options){
 checkedGraph(f);
 const d=driver(native,target), c=d.c, tick=count(options);
 const program={format:PROGRAM,role:'provider',initial:f.start,rows:f.rows.map(r=>{
    if(!own(target.actions,r.intent))throw fail('retained-factor-causal-gap','logical output has no supplied realization',{intent:r.intent});
    return {act:target.actions[r.intent],on:empty()};
 })};
 const todo=entries(c).map(s=>({s,pc:f.start,trail:null})),seen=new Set(),termini=new Set();
 const path=(p,last)=>{
   const out=last?[last]:[];for(;p;p=p.prev)out.push(p.token);return out.reverse().filter(Boolean);
 };
 for(let i=0;i<todo.length;i++){
   tick();const {s,pc,trail}=todo[i],k=stable([s,pc]);if(seen.has(k))continue;seen.add(k);
   const offered=s.wake?menu(c,s):[null];let choices=offered;
   if(s.wake==='provider'){
      const a=program.rows[pc].act;
      if(!offered.some(x=>same(x,a)))throw fail('retained-factor-causal-gap','realized lower instruction lacks a native grant',
         {intent:f.rows[pc].intent,action:a,view:s.view??'start',trace:path(trail)});
      choices=[a];
   }
   need(choices.length>0,'missing native enabled interaction');
   for(const a of choices){
     const outgoing=advance(c,s,a);need(outgoing.length>0,'native primitive deadlock');
     for(const e of outgoing){
       tick();
       if(e.bad)throw fail('retained-factor-provider-refuted',e.bad,
          {trace:path(trail,e.token),observedAction:a,logicalRow:pc});
       if(e.complete){termini.add(stable([e.next,pc]));continue;}
       let after=pc;
       if(e.next.wake==='provider'&&e.next.view!==null){
          const actual=e.next.view;
          const logical=d.toLogical(actual),r=f.rows[pc];
          if(!own(r.on,logical))throw fail('retained-factor-causal-gap','logical provider branch does not cover actual delivery',
             {actual,logical,trace:path(trail,e.token)});
          after=r.on[logical];
          const on=program.rows[pc].on;
          need(!own(on,actual)||on[actual]===after,'noncausal branch lift');
          on[actual]=after;
       }
       todo.push({s:e.next,pc:after,trail:{prev:trail,token:e.token}});
     }
   }
 }
 need(termini.size>0,'no legal physical completion of fixed factor');
 return {program,scope:d.scope,used:seen.size,settled:termini.size};
}
export function rebindProviderFactor(graph,native,target,options){
 return protect(()=>{
   const x=assemble(graph,native,target,options);
   const p=certifyTimedProvider(identity(native),x.program,undefined,options);
   if(p.status!=='timed-provider-certified')return p;
   return {status:'provider-factor-rebound',
      artifact:{format:BINDING,factor:digest(graph),scope:x.scope,program:x.program,proof:p.artifact},
      causal:{status:'native-causal-graph-realized',used:x.used,settled:x.settled},
      provider:{status:'checked-native-universal-provider',closure:p.artifact.closure}};
 });
}
export function checkProviderRebind(graph,native,target,artifact,options){
 return protect(()=>{
   const x=assemble(graph,native,target,options);
   need(exact(artifact,['format','factor','scope','program','proof'])&&artifact.format===BINDING&&
       artifact.scope===x.scope&&artifact.factor===digest(graph),'stale factor realization scope');
   need(same(x.program,artifact.program)&&same(artifact.program,artifact.proof.program),'native program changed the retained factor or its checked binding');
   const r=checkTimedProvider(identity(native),artifact.proof,options);
   return r.status==='timed-provider-checked'?{status:'checked-provider-rebind',causal:'native-causal-graph-realized',
      provider:'checked-native-universal-provider',used:x.used,closure:r.closure}:r;
 });
}
