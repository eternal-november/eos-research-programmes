import {zero,add,mul,div,cmp,parse,show,satisfies} from '../interruptible-hybrid/source.mjs';
import {need,exact,same} from '../timed-open-capabilities/race.mjs';
import {certifyStochasticRace,runStochasticRace} from '../stochastic-interruptible-interaction/synthesis.mjs';
import {PROGRAM,cap,key,digest,one,total,meter,positive} from '../stochastic-interruptible-interaction/law.mjs';
import {GRAPH,originalJob,checkQuantitativeBoundary} from './boundary.mjs';

const ARTIFACT='quantitative-timed-client/v1';
const own=(x,k)=>Object.hasOwn(x,k);
const nat=n=>Number.isSafeInteger(n)&&n>=0;
function decode(B,r,tick){
 need(B?.format===GRAPH&&Array.isArray(B.nodes)&&B.nodes.length&&Array.isArray(B.roots)&&B.roots.length&&
   nat(B.dimension)&&B.dimension>0&&nat(B.transientDimension)&&B.transientDimension>0,'invalid quantitative boundary');
 need(exact(r,['invariant','modes','predicates','floor'])&&Array.isArray(r.modes)&&r.modes.length&&r.modes.every(q=>B.modes.includes(q)),
   'invalid requested endpoint modes');
 const vector=(x,width)=>{need(Array.isArray(x)&&x.length===width,'wrong retained-coordinate width');return x.map(v=>parse(v));};
 const goals=(xs,width)=>{need(Array.isArray(xs),'expected affine constraints');return xs.map(h=>({a:vector(h.a,width),b:parse(h.b)}));};
 const inv=goals(r.invariant,B.transientDimension),goal=goals(r.predicates,B.dimension),floor=parse(r.floor);
 need(cmp(floor,zero)>=0&&cmp(floor,one)<=0,'floor outside [0,1]');
 const index=i=>nat(i)&&i<B.nodes.length;
 const law=(atoms)=>need(atoms.length>0&&atoms.every(e=>positive(e.p))&&cmp(total(atoms.map(e=>e.p)),one)===0,'a conditional row must contain its exact positive probability mass');
 const roots=B.roots.map(r=>{need(index(r.to),'invalid entry id');return {...r,p:parse(r.p)};});law(roots);
 const counts=Array(B.nodes.length).fill(0);
 const nodes=B.nodes.map(x=>{
   tick();
   const c=x.color,open=c.clientWake,x0=vector(c.x,B.transientDimension);
   need(Array.isArray(c.menu)&&(open?typeof c.observation==='string'&&c.menu.length>0:c.observation===null&&c.menu.length===0),
     'invalid declared upper view or grant');
   const rows=new Map((open?c.menu:[null]).map(a=>[key(a),[]]));
   for(const {input,p,to,settled,bad,pre} of x.arcs){
     tick();const bucket=rows.get(key(input));need(bucket,'invented grant or hidden actor action');
     const load=parse(p);
     if(bad)bucket.push({p:load,bad});
     else{
       const safe=satisfies(inv,vector(pre,B.transientDimension));
       if(to!==undefined){
         need(index(to),'unknown quantitative successor');counts[to]++;
         bucket.push({p:load,to,...(!safe?{bad:'client invariant before reset'}:{})});
       }else {
         const y=vector(settled.x,B.dimension);
         bucket.push({p:load,...(!safe?{bad:'client invariant at deadline'}:
           {settled:r.modes.includes(settled.mode)&&satisfies(goal,y)})});
       }
     }
   }
   rows.forEach(law);
   return {rows,open,view:c.observation,mode:c.mode,safe:satisfies(inv,x0)};
 });
 // Acyclicity is inherited from bounded physical progress. Check it on the
 // supplied graph too; malformed boundary input must not synthesize a policy.
 const queue=counts.flatMap((c,i)=>c===0?[i]:[]);
 for(let i=0;i<queue.length;i++)for(const a of nodes[queue[i]].rows.values())
   for(const x of a)if(own(x,'to')&&--counts[x.to]===0)queue.push(x.to);
 need(queue.length===nodes.length,'cyclic quantitative summary; no bounded progress witness');
 return {nodes,roots,floor,choices:[...new Map(B.nodes.flatMap(n=>n.color.menu).map(a=>[key(a),a])).values()]};
}
function close(M,stack,tick){
 const parts=new Map();let hit=zero,miss=zero;
 while(stack.length){
   tick();
   const f=stack.pop();
   if(f.bad)return {bad:true};
   if(own(f,'settled')){if(f.settled)hit=add(hit,f.p);else miss=add(miss,f.p);continue;}
   const n=M.nodes[f.to];
   if(!n.safe)return {bad:true};
   if(n.open){
      if(!parts.has(n.view))parts.set(n.view,new Map());
      const w=parts.get(n.view);w.set(f.to,add(w.get(f.to)??zero,f.p));
   }else for(const e of n.rows.get(key(null)))stack.push({...e,p:mul(f.p,e.p)});
 }
 const next=new Map();
 for(const [obs,ps] of parts){
   const w=total([...ps.values()]);
   next.set(obs,{w,belief:[...ps.entries()].sort((a,b)=>a[0]-b[0]).map(([i,p])=>[i,div(p,w)])});
 }
 need(cmp(add(add(hit,miss),total([...next.values()].map(x=>x.w))),one)===0,'lost mass at an actual upper cut');
 return {hit,next};
}
function initial(M,tick){
 const r=close(M,M.roots.slice(),tick);
 if(r.bad)return null;
 need(r.next.size===1&&r.next.has('start')&&cmp(r.next.get('start').w,one)===0,'unassured initial upper grant');
 return r.next.get('start').belief;
}
function solve(M,tick){
 const root=initial(M,tick);if(!root)return {best:null,beliefs:0};
 const cache=new Map();
 function solveAt(B){
   tick();const k=key(B);if(cache.has(k))return cache.get(k);
   let best=null;
   for(const a of M.choices){
      if(!B.every(([i])=>M.nodes[i].rows.has(key(a))))continue;
      const x=close(M,B.flatMap(([i,p])=>M.nodes[i].rows.get(key(a)).map(e=>({...e,p:mul(e.p,p)}))),tick);
      if(x.bad)continue;
      let score=x.hit,ok=true;const next={};
      for(const [obs,o] of x.next){
         const cut=solveAt(o.belief);if(!cut){ok=false;break;}
         score=add(score,mul(o.w,cut.value));next[obs]=cut;
      }
      if(ok&&(!best||cmp(score,best.value)>0))best={value:score,a,next};
   }
   cache.set(k,best);return best;
 }
 return {best:solveAt(root),beliefs:cache.size};
}
function exportProgram(root){
 const todo=[root],ids=new Map([[root,0]]),rows=[];
 for(const r of todo){
   const on={};
   for(const [k,v] of Object.entries(r.next)){
      if(!ids.has(v)){ids.set(v,todo.length);todo.push(v);}
      on[k]=ids.get(v);
   }
   rows.push({act:r.a,on});
 }
 return {format:PROGRAM,role:'client',initial:0,rows};
}
function audit(M,p,tick){
 need(p?.format===PROGRAM&&p.role==='client'&&Array.isArray(p.rows)&&p.rows.length>0,'malformed upper executable');
 const idx=i=>nat(i)&&i<p.rows.length;
 need(idx(p.initial)&&p.rows.every(r=>r.on&&typeof r.on==='object'&&!Array.isArray(r.on)&&Object.values(r.on).every(idx)),
   'malformed upper branch destinations');
 const b=initial(M,tick);need(b,'no safe upper entry');
 const memo=new Map();
 function value(i,pc){
   tick();const k=i+':'+pc;if(memo.has(k))return memo.get(k);
   const n=M.nodes[i],r=p.rows[pc];
   const actions=n.rows.get(key(n.open?r.act:null));
   need(n.safe&&actions,'unsafe cut or ungranted instruction');
   let sum=zero;
   for(const a of actions){
      need(!a.bad,'positive unsafe outcome in proposed upper image');
      let q;
      if(own(a,'settled'))q=a.settled?one:zero;
      else{
        const succ=M.nodes[a.to];let next=pc;
        if(succ.open){need(own(r.on,succ.view),'missing actual delivered branch');next=r.on[succ.view];}
        q=value(a.to,next);
      }
      sum=add(sum,mul(a.p,q));
   }
   memo.set(k,sum);return sum;
 }
 return total(b.map(([i,w])=>mul(w,value(i,p.initial))));
}
export function compileQuantitativeClient(boundary,request,options){
 return cap(()=>{
   const tick=meter(options),M=decode(boundary,request,tick),o=solve(M,tick);
   if(!o.best)return {status:'no-safe-client-in-quantitative-boundary',beliefs:o.beliefs,nativeNonexistence:false};
   const best=show(o.best.value);
   if(cmp(o.best.value,M.floor)<0)return {status:'client-floor-unattainable-in-quantitative-boundary',best,
     beliefs:o.beliefs,nativeNonexistence:false};
   const program=exportProgram(o.best);
   need(cmp(audit(M,program,tick),o.best.value)===0,'emitted image disagrees with summary exact value');
   return {status:'quantitative-client-compiled',value:best,beliefs:o.beliefs,
      artifact:{format:ARTIFACT,boundary:digest(boundary),request,program,value:best}};
 });
}
export function checkQuantitativeClient(boundary,client,options){
 return cap(()=>{
   need(client?.format===ARTIFACT&&client.boundary===digest(boundary),'stale quantitative client scope');
   const tick=meter(options),M=decode(boundary,client.request,tick),v=audit(M,client.program,tick),value=show(v);
   need(value===client.value&&cmp(v,M.floor)>=0,'wrong exact value or floor');
   return {status:'checked-quantitative-client',value};
 },'quantitative-client-evidence-rejected');
}
export function recheckQuantitativeOriginal(source,client,options){
 return cap(()=>certifyStochasticRace(originalJob(source,client.request),client.program,options));
}
export function checkQuantitativeAssembly(source,boundary,client,options){
 const b=checkQuantitativeBoundary(source,boundary,options);
 if(b.status!=='checked-quantitative-boundary')return b;
 const c=checkQuantitativeClient(boundary.boundary,client,options);
 if(c.status!=='checked-quantitative-client')return c;
 const native=recheckQuantitativeOriginal(source,client,options);
 if(native.status!=='native-timed-verified')return native;
 return native.value===c.value?{status:'checked-quantitative-assembly',value:c.value,native}:
   {status:'quantitative-client-evidence-rejected',reason:'original whole-law value differs'};
}
export function runQuantitativeAssembly(source,boundary,client,options){
 const a=checkQuantitativeAssembly(source,boundary,client,options);
 if(a.status!=='checked-quantitative-assembly')return {status:'refused-before-dispatch',checked:a};
 return runStochasticRace(originalJob(source,client.request),a.native.artifact,options);
}
