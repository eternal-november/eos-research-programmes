// A simple full augmented product interpreted directly from the supplied
// directed equations and original initialization. No derived table,
// topological schedule, compiler solver, or generated proof is read here.
import {rational,add,mul,cmp,show,zero} from '../rational.mjs';
import {checked,readSource,stateCell,delayCell,require,exact,meter,digest,own} from './source.mjs';

const q=(c,p)=>c+'.'+p;
const Q=(a,b=1n)=>rational(a,b);
const ARTIFACT='original-checked-feedback-image/v1';
export const manifest=(job,image)=>({format:ARTIFACT,source:digest(job),image:digest(image)});
export function originalKernel(m,x,op){
 const A=m.W.commands[op];
 return m.atoms.map(({values,m:mass})=>{
   const outputs=new Map(),stack=new Set();
   function from([kind,c,p]){
      switch(kind){
        case 'port':{
          const at=q(c,p);
          if(!outputs.has(at)){
             require(!stack.has(at),'cycle encountered in original directed law','unresolved-instantaneous-feedback');
             stack.add(at);const raw=m.W.components[c].outputs[p];outputs.set(at,value(c,raw.term));stack.delete(at);
          }
          return outputs.get(at);
        }
        case 'delay':return x[delayCell(c)];
        case 'command':return A[c];
        case 'draw':return values[c];
        default:throw Error('validated signal sort disappeared');
      }
   }
   function value(c,[op,a,b,d]){
      switch(op){
        case 'lit':return b;
        case 'old':return x[stateCell(c,a)];
        case 'in':return from(m.wires.get(q(c,a)));
        case 'not':return !value(c,a);
        case 'eq':return value(c,b)===value(c,d);
        case 'xor':return value(c,a)?!value(c,b):value(c,b);
        case 'if':return value(c,a)?value(c,b):value(c,d);
        default:throw Error('validated finite law disappeared');
      }
   }
   // All right-hand sides refer to x, never to nxt, even if the
   // demand traversal encounters one receiver before its sender.
   const nxt=Object.create(null);
   for(const [c,C] of Object.entries(m.W.components))
     for(const [l,rule] of Object.entries(C.next))nxt[stateCell(c,l)]=value(c,rule);
   for(const r of m.W.registers)nxt[delayCell(r.id)]=from(r.source);
   return {x:{...nxt},raw:from(m.W.report),weight:Q(mass,m.scale)};
 });
}
const entries=m=>m.initial.map(a=>({...a,w:Q(a.w),queue:[],tick:0}));
function successor(m,s,op){
 const time=s.tick+1,cut=BigInt(time);
 return originalKernel(m,s.x,op).map(a=>{
   const r=m.routes.get(op).get(a.raw),pending=s.queue.slice();
   if(r.report!==null)pending.push({content:r.report,due:cut+BigInt(r.delay)});
   const seen=pending.filter(p=>p.due===cut).map(p=>p.content);
   return {x:a.x,raw:a.raw,w:mul(s.w,a.weight),g:s.g,tick:time,view:JSON.stringify(seen),
     queue:pending.filter(p=>p.due>cut)};
 });
}
function admissible(m,x){return m.assertions.cutGuard?.holds(x)??true;}
function checkedRows(m,img){
 const index=i=>Number.isSafeInteger(i)&&i>=0&&i<img.rows.length;
 require(exact(img,['rows','start'])&&Array.isArray(img.rows)&&img.rows.length&&
    img.rows.length===Object.keys(img.rows).length&&index(img.start),'invalid proposed native instruction image','invalid-original-feedback-image');
 const ports=new Map(Object.entries(m.targetPorts).map(([op,port])=>[port,op]));
 for(const row of img.rows)require(exact(row,['done'])&&row.done===true||
    exact(row,['port','exits'])&&ports.has(row.port)&&row.exits&&typeof row.exits==='object'&&!Array.isArray(row.exits)&&
    Object.entries(row.exits).every(([k,n])=>index(n)&&validView(k)),'invalid native instruction row','invalid-original-feedback-image');
 return ports;
}
function validView(key){
 try{
   const x=JSON.parse(key);
   return Array.isArray(x)&&x.every(k=>typeof k==='string')&&JSON.stringify(x)===key;
 }catch{return false;}
}
function current(m,im,ports,s,pc){
 const row=im.rows[pc];
 if(s.tick===m.menus.length)return row.done===true&&m.assertions.doctrine.done(s.x)?{terminal:true}:
    {bad:'original terminal assertion or settlement failed'};
 const op=ports.get(row.port);
 if(!m.menus[s.tick].includes(op))return {bad:'directive outside the original native grant'};
 return {op,port:row.port,successors:successor(m,s,op).map(next=>({...next,
     pc:own(row.exits,next.view)?row.exits[next.view]:null}))};
}
export function checkFeedbackOriginal(job,img,{budget}={}){
 return checked(()=>{
  const m=readSource(job),tick=meter(budget),ports=checkedRows(m,img);
  const value=m.assertions.doctrine.floors.map(()=>zero);
  const todo=entries(m).map(s=>({s,pc:img.start,trace:[]}));let terminals=0;
  const reject=(reason,trace)=>({status:'original-feedback-rejected',reason,trace});
  while(todo.length){
   tick();
   const {s,pc,trace}=todo.pop();
   if(!admissible(m,s.x))return reject('original command-cut safety violated',trace);
   const c=current(m,img,ports,s,pc);
   if(c.bad)return reject(c.bad,trace);
   if(c.terminal){
      ++terminals;value[s.g]=add(value[s.g],mul(s.w,Q(m.assertions.doctrine.score(s.x))));continue;
   }
   for(const n of c.successors){
      const t=[...trace,{tick:n.tick,port:c.port,raw:n.raw,delivered:JSON.parse(n.view)}];
      if(n.pc===null)return reject('missing actual delivered branch',t);
      todo.push({s:n,pc:n.pc,trace:t});
   }
  }
  require(terminals>0,'no original completed trace','invalid-original-feedback-image');
  const good=value.every((w,i)=>cmp(w,Q(m.assertions.doctrine.floors[i]))>=0n);
  return {status:good?'original-feedback-verified':'original-feedback-floor-missed',
     value:value.map(show),terminals};
 });
}
export function checkFeedback(job,artifact,options){
 return checked(()=>{
   require(artifact?.program&&digest(artifact.manifest??null)===digest(manifest(job,artifact.program)),
     'declared world/target/specification or image changed','stale-feedback-artifact');
   return checkFeedbackOriginal(job,artifact.program,options);
 });
}
export function runFeedback(job,artifact,options={}){
 const gate=checkFeedback(job,artifact,options);
 if(gate.status!=='original-feedback-verified')return {status:'refused-before-dispatch',gate};
 return checked(()=>{
   const m=readSource(job),img=artifact.program,ports=checkedRows(m,img),choices=options.choices??[];
   require(Array.isArray(choices)&&choices.every(n=>Number.isSafeInteger(n)&&n>=0),'bad reference support choices');
   let i=0,pc=img.start;
   const take=xs=>{
     const p=xs[xs.length===1?0:choices[i++]??0];
     require(p,'no such positive original support atom','invalid-feedback-reference-schedule');return p;
   };
   let s=take(entries(m));const trace=[];
   for(;;){
      const c=current(m,img,ports,s,pc);
      require(!c.bad,'original reference run lost its checked premises');
      if(c.terminal)return {status:'original-feedback-completed',trace,x:s.x,mass:show(s.w)};
      s=take(c.successors);pc=s.pc;
      trace.push({tick:s.tick,address:c.port,delivered:JSON.parse(s.view)});
   }
 });
}
// Direct comparison: tree search updates unnormalized exact population
// under every allowed grant, partitioning only by actual deliveries.
// Restricted to one group to compare a scalar optimum without pooling.
export function directBest(job,{budget}={}){
 return checked(()=>{
   const m=readSource(job),tick=meter(budget);
   require(m.assertions.doctrine.floors.length===1,'scalar direct baseline needs one population','unsupported-feedback-profile');
   function best(n,xs){
     tick();
     if(!xs.every(x=>admissible(m,x.x)))return null;
     if(n===m.menus.length){
        if(!xs.every(x=>m.assertions.doctrine.done(x.x)))return null;
        return xs.reduce((a,x)=>add(a,mul(x.w,Q(m.assertions.doctrine.score(x.x)))),zero);
     }
     let val=null;
     for(const act of m.menus[n]){
       const ys=new Map();
       for(const s of xs)for(const r of successor(m,s,act)){
         tick();if(!ys.has(r.view))ys.set(r.view,[]);ys.get(r.view).push(r);
       }
       let w=zero;
       for(const hs of ys.values()){
         const k=best(n+1,hs);
         if(k===null){w=null;break;}
         w=add(w,k);
       }
       if(w!==null&&(val===null||cmp(w,val)>0n))val=w;
     }
     return val;
   }
   const val=best(0,entries(m));
   return {status:'direct-original-feedback-comparison',value:val===null?null:show(val),
      meets:val!==null&&cmp(val,Q(m.assertions.doctrine.floors[0]))>=0n};
 });
}
