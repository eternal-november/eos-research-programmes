import {randomBytes} from 'node:crypto';
import {rat,parse,show,zero,add,mul,div,cmp} from '../interruptible-hybrid/source.mjs';
import {rational,parseRat,show as print,cmp as compare,zero as bottom,one as top} from '../rational.mjs';
import {runnerCut,lowerAtRunnerReturn,checkRunnerLower} from '../runner-cut.mjs';
import {PROGRAM,read,validateProgram,key,digest,one,total,meter,cap} from './law.mjs';

const ARTIFACT='checked-joint-timed-image/v1';
const own=(x,k)=>Object.hasOwn(x,k);
const need=(b,r)=>{if(!b)throw Error(r);};
const same=(x,y)=>key(x)===key(y);
const valid=p=>p!==null&&typeof p==='object'&&!Array.isArray(p);
const resolved=(status,reason)=>({status,reason});
function insert(group,s,p){
 const k=key(s),r=group.get(k);
 group.set(k,{s,p:r?add(r.p,p):p});
}
// Push the ENTIRE joint weighted state through silent native primitives.
// A next observation can aggregate different latent states, not resample
// them. Terminal probability is accounted for before normalizing.
function close(model,pending,tick){
 const groups=new Map();let good=zero,miss=zero;
 while(pending.length){
   tick();
   const e=pending.pop();
   if(e.bad)return {bad:e.bad};
   if(own(e,'terminal')){
     if(e.terminal)good=add(good,e.p);else miss=add(miss,e.p);
     continue;
   }
   if(e.s.n.wake==='client'){
     const view=e.s.n.view??'start';
     if(!groups.has(view))groups.set(view,new Map());
     insert(groups.get(view),e.s,e.p);
     continue;
   }
   for(const h of model.step(e.s))pending.push({...h,p:mul(e.p,h.p)});
 }
 const next=new Map();
 for(const [obs,ps] of groups){
   const values=[...ps.values()],mass=total(values.map(r=>r.p));
   const posterior=values.map(r=>({...r,p:div(r.p,mass)})).sort((a,b)=>key(a.s).localeCompare(key(b.s)));
   next.set(obs,{mass,posterior});
 }
 need(cmp(add(add(good,miss),total([...next.values()].map(o=>o.mass))),one)===0,'silent-prefix analysis lost or gained probability');
 return {good,miss,next};
}
function optimum(model,tick){
 const start=close(model,model.initial.slice(),tick);
 if(start.bad)return {bad:start.bad};
 need(start.next.size===1&&start.next.has('start')&&cmp(start.next.get('start').mass,one)===0,'profile requires an assured initial upper grant');
 const memo=new Map(),active=new Set();
 function val(belief){
   tick();const k=key(belief);
   if(memo.has(k))return memo.get(k);
   need(!active.has(k),'cycle contradicts the supplied finite physical horizon');active.add(k);
   let best=null;
   for(const action of model.choices){
     tick();
     if(!belief.every(r=>model.menu(r.s).some(a=>same(a,action))))continue;
     const weighted=[];
     for(const {s,p} of belief)for(const e of model.step(s,action))weighted.push({...e,p:mul(p,e.p)});
     const c=close(model,weighted,tick);
     if(c.bad)continue;
     let v=c.good,possible=true;const edges={};
     for(const [obs,g] of c.next){
       const q=val(g.posterior);
       if(!q){possible=false;break;}
       v=add(v,mul(g.mass,q.value));edges[obs]=q;
     }
     if(possible&&(best===null||cmp(v,best.value)>0))best={value:v,act:action,edges};
   }
   active.delete(k);memo.set(k,best);return best;
 }
 const root=val(start.next.get('start').posterior);
 return {root,beliefs:memo.size};
}
function emit(root){
 const todo=[root],ids=new Map([[root,0]]),rows=[];
 for(let i=0;i<todo.length;i++){
   const h=todo[i],on={};
   for(const [obs,b] of Object.entries(h.edges)){
      if(!ids.has(b)){ids.set(b,todo.length);todo.push(b);}
      on[obs]=ids.get(b);
   }
   rows.push({act:h.act,on});
 }
 return {format:PROGRAM,role:'client',initial:0,rows};
}
function stepImage(model,p,s,pc){
 const a=s.n.wake==='client'?p.rows[pc].act:null;
 return model.step(s,a).map(e=>{
   if(e.bad||own(e,'terminal'))return e;
   if(e.s.n.wake!=='client'||e.s.n.view===null)return {...e,pc};
   const r=p.rows[pc].on;
   return own(r,e.s.n.view)?{...e,pc:r[e.s.n.view]}:{...e,bad:'missing actual upper report handler'};
 });
}
const convert=p=>rational(p[0],p[1]);
// Build the original-law graph from the ACTUAL supplied image. It has no
// beliefs, winning-choice tables, policy scores or compiler trace receipts.
function nativeGraph(model,p,tick){
 validateProgram(model.ctx,'client',p);
 const todo=[],ids=new Map(),rows=[null];
 function add(s,pc,trail){
   tick();const k=key([s,pc]);
   if(!ids.has(k)){
     ids.set(k,rows.length);rows.push(null);todo.push({s,pc,trail,id:rows.length-1});
   }
   return ids.get(k);
 }
 rows[0]=[model.initial.map(({s,p:w})=>({next:add(s,p.initial,null),p:convert(w)}))];
 for(const {s,pc,id,trail} of todo){
   const edges=[];
   for(const e of stepImage(model,p,s,pc)){
     tick();const link={prev:trail,event:e.event};
     if(e.bad){
       const trace=[];for(let t=link;t;t=t.prev)trace.push(t.event);
       return {status:'native-timed-safety-rejected',reason:e.bad,trace:trace.reverse()};
     }
     edges.push(own(e,'terminal')?{exit:e.terminal?'goal':'miss',p:convert(e.p)}:
        {next:add(e.s,e.pc,link),p:convert(e.p)});
   }
   rows[id]=[edges];
 }
 return {status:'native-timed-graph',rows};
}
const payoff=k=>k==='goal'?top:k==='miss'?bottom:null;
// Encode proof as portable exact rational strings. Verification replays
// original laws, then invokes the existing runner Bellman certificate scan.
function evaluate(model,p,tick,offered){
 const g=nativeGraph(model,p,tick);
 if(g.status!=='native-timed-graph')return g;
 const cut=runnerCut(g.rows,0);
 if(cut.status!=='checked-cut'||!cut.sureReturn)
   return resolved('stochastic-timed-unresolved','no sure original deadline settlement');
 let proof=offered;
 if(proof===undefined){
   const r=lowerAtRunnerReturn(g.rows,0,payoff);
   if(r.status!=='exact-lower-at-return')return r;
   proof=r.certificate.map(({state,v,choice})=>({state,v:print(v),choice}));
 }
 need(Array.isArray(proof)&&proof.every(w=>valid(w)&&typeof w.v==='string'),'malformed native probability witness');
 const v=checkRunnerLower(g.rows,0,payoff,proof.map(w=>({...w,v:parseRat(w.v)})));
 if(!v)return resolved('native-timed-evidence-rejected','wrong original-law probability certificate');
 const value=print(v),nodes=g.rows.length,meets=compare(v,convert(model.threshold))>=0n;
 return {status:meets?'native-timed-verified':'native-timed-floor-missed',value,nodes,proof,sureSafe:true};
}
const stamp=(job,p)=>({format:ARTIFACT,source:digest(job),program:digest(p)});
export function certifyStochasticRace(job,program,options){
 return cap(()=>{
   const m=read(job),r=evaluate(m,program,meter(options));
   if(r.status!=='native-timed-verified')return r;
   return {...r,artifact:{manifest:stamp(job,program),program,proof:r.proof,value:r.value}};
 });
}
export function checkStochasticRace(job,artifact,options){
 return cap(()=>{
   need(artifact?.program&&same(artifact.manifest,stamp(job,artifact.program)),'stale native timed image or source');
   need(Array.isArray(artifact.proof),'missing original-law probability certificate');
   const r=evaluate(read(job),artifact.program,meter(options),artifact.proof);
   if(r.status==='native-timed-verified'&&r.value!==artifact.value)
     return resolved('native-timed-evidence-rejected','incorrect claimed native floor witness');
   return r;
 },'native-timed-evidence-rejected');
}
export function compileStochasticRace(job,options){
 return cap(()=>{
   const m=read(job),o=optimum(m,meter(options));
   if(!o.root)return {status:'no-safe-policy-in-exact-timed-profile',beliefs:o.beliefs??0,reason:o.bad??null};
   if(cmp(o.root.value,m.threshold)<0)
     return {status:'floor-unattainable-in-exact-timed-profile',best:show(o.root.value),beliefs:o.beliefs};
   const image=emit(o.root),checked=certifyStochasticRace(job,image,options);
   if(checked.status!=='native-timed-verified')return checked;
   need(checked.value===show(o.root.value),'original-law verification disagreed with the synthesis calculation');
   return {status:'compiled-stochastic-timed',value:checked.value,beliefs:o.beliefs,
      nativeStates:checked.nodes,artifact:checked.artifact};
 });
}
function randomIndex(edges){
 function randomBelow(n){
   if(n===1n)return 0n;
   const bits=(n-1n).toString(2).length, size=Math.ceil(bits/8),mask=(1n<<BigInt(bits))-1n;
   for(;;){const a=BigInt('0x'+randomBytes(size).toString('hex'))&mask;if(a<n)return a;}
 }
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
 let scale=1n;for(const {p} of edges)scale=scale/gcd(scale,p[1])*p[1];
 let v=randomBelow(scale);
 for(const [i,{p}] of edges.entries()){
   const w=p[0]*(scale/p[1]);if(v<w)return i;v-=w;
 }
 throw Error('original probability row is not normalized');
}
export function runStochasticRace(job,artifact,options={}){
 const verdict=checkStochasticRace(job,artifact,options);
 if(verdict.status!=='native-timed-verified')return {status:'refused-before-dispatch',checked:verdict};
 return cap(()=>{
    const {schedule}=options,p=artifact.program,m=read(job),tick=meter(options);
    need(schedule===undefined||Array.isArray(schedule)&&schedule.every(i=>Number.isSafeInteger(i)&&i>=0),'bad explicit support schedule');
    let i=0,pc=p.initial,product=one;
    function take(xs){
      need(xs.length&&cmp(total(xs.map(e=>e.p)),one)===0,'invalid native probability row');
      const choice=xs.length===1?0:schedule===undefined?randomIndex(xs):schedule[i++]??0;
      const e=xs[choice];need(e,'schedule selects no positive authored atom');product=mul(product,e.p);return e;
    }
    let {s}=take(m.initial);const trace=[];
    for(;;){
      tick();const e=take(stepImage(m,p,s,pc));trace.push(e.event);
      need(!e.bad,'unexpected original-law rejection after dispatch');
      if(own(e,'terminal'))return {status:'native-timed-completed',goal:e.terminal,probabilityOfPath:show(product),trace};
      s=e.s;pc=e.pc;
    }
 });
}
