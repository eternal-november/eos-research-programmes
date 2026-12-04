// The direct host uses declared layouts and raw component laws; the
// derived table, its queue and its violation latch never enter this path.
import {originalKernel} from '../guarded-causal-feedback/original.mjs';
import {rational,show,cmp,add,mul,zero} from '../rational.mjs';
import {readJob,checked,exact,require,own,meter,digest,clockedPiece} from './source.mjs';
import {interpretTape} from '../temporal-obligations/occurrences.mjs';

const Q=(n,d=1n)=>rational(n,d);
const IMAGE='original-checked-authorized-reconfiguration/v1';
export const manifest=(job,image)=>({format:IMAGE,scope:digest(job),code:digest(image)});
const roots=m=>m.start.map(r=>({x:r.x,g:r.g,mass:Q(r.w),mail:[],phase:0,tape:[]}));
function sourceStep(M,s,act,tick){
 const A=M.actions[act],departure=s.x.layout,at=s.x.time;
 const denied=reason=>[{bad:reason,trail:[{time:at,kind:'denied',operation:act}]}];
 if(!M.menus[s.phase]?.includes(act)||!A.from.includes(departure))return denied('original arrangement authority');
 if(A.charge>s.x.remaining)return denied('original transition cost is unaffordable');
 if(at+A.ticks.length>M.horizon)return denied('original physical horizon would be exceeded');
 const x0={...s.x,remaining:s.x.remaining-A.charge};
 const paid={time:at,kind:'charged',paid:A.charge,remaining:x0.remaining,layout:departure};
 const T=M.temporal;
 const record=(tape,before,after,atom)=>{
   if(!T)return tape;
   tick();return tape.concat(clockedPiece(T,before,after,atom));
 };
 let turns=[{x:x0,mass:s.mass,trail:[paid],label:null,
   tape:record(s.tape,s.x,x0,{kind:'charged',action:act})}];
 const C=M.layouts.get(departure).law;
 if(!M.safe(x0))return [{bad:'original requirement after paying native cost',trail:[paid]}];
 for(const op of A.ticks){
   const next=[];
   for(const h of turns){
      const v=h.x,physical=Object.fromEntries(M.cells.map(k=>[k,v[k]]));
      for(const k of originalKernel(C,physical,op)){
         tick();const x={...k.x,layout:departure,time:v.time+1,remaining:x0.remaining};
         const atom={kind:'physical-tick',action:act,operation:op};
         const trail=h.trail.concat({time:x.time,kind:'physical-tick',operation:op,layout:departure});
         if(!M.safe(x))return [{bad:'original requirement inside a native transition',trail}];
         next.push({x,mass:mul(h.mass,k.weight),trail,label:k.raw,tape:record(h.tape,v,x,atom)});
      }
   }
   turns=next;
 }
 return turns.map(h=>{
   const to=A.to===null?departure:A.to,x={...h.x,layout:to};
   const commit={kind:'physical-rewire-commit',action:act,from:departure,to};
   const trail=A.to===null?h.trail:h.trail.concat({time:x.time,kind:commit.kind,from:departure,to});
   if(!M.safe(x))return {bad:'original requirement after rewire commit',trail};
   const d=M.routes.get(act).get(h.label),visible=[],mail=[];
   const pending=s.mail.slice();
   if(d.report!==null)pending.push({okAt:x.time+d.after,message:d.report});
   for(const k of pending){
      if(k.okAt>x.time)mail.push(k);else visible.push(k.message);
   }
   let tape=A.to===null?h.tape:record(h.tape,h.x,x,commit);
   for(const label of visible)tape=record(tape,x,x,{kind:'deliver',label});
   return {x,g:s.g,mass:h.mass,mail,phase:s.phase+1,visible,tape,
      trail:trail.concat({time:x.time,kind:'actual-callback',view:visible})};
 });
}
const originalSet=M=>new Map(Object.entries(M.addresses).map(([k,p])=>[p,k]));
function validImage(M,img){
 const index=i=>Number.isSafeInteger(i)&&i>=0&&i<img.rows.length;
 require(exact(img,['start','rows'])&&Array.isArray(img.rows)&&img.rows.length===Object.keys(img.rows).length&&index(img.start),
   'malformed arrangement controller image','original-arrangement-invalid');
 const ports=originalSet(M);
 for(const r of img.rows)require(exact(r,['done'])&&r.done===true||exact(r,['port','exits'])&&ports.has(r.port)&&r.exits&&
   typeof r.exits==='object'&&!Array.isArray(r.exits)&&Object.values(r.exits).every(index),
   'malformed arrangement directive','original-arrangement-invalid');
 return ports;
}
function terminalTemporal(M,s,tick){
 return M.temporal?interpretTape(M.temporal.clauses,s.tape,true,tick):null;
}
function follow(M,p,ports,s,pc,tick){
 const r=p.rows[pc];
 if(!M.safe(s.x))return {bad:'original entry invariant'};
 if(s.phase===M.menus.length){
    if(r.done!==true||!M.doctrine.done(s.x))return {bad:'original terminal obligation'};
    const v=terminalTemporal(M,s,tick);
    return v?.status==='bad-prefix'?{bad:'original temporal requirement',witness:v.witness}:{done:true};
 }

 if(r.done===true)return {bad:'settled before the authored obligation sequence'};
 const act=ports.get(r.port),next=sourceStep(M,s,act,tick);
 return {next:next.map(h=>{
    if(h.bad)return h;
    const obs=JSON.stringify(h.visible);
    return own(r.exits,obs)?{...h,pc:r.exits[obs]}:{bad:'missing original native delivery branch',trail:h.trail};
 }),port:r.port};
}
export function checkOriginalArrangement(job,program,{budget,includeTemporalTapes=false}={}){
 return checked(()=>{
    const m=readJob(job),tick=meter(budget??2_000_000),ports=validImage(m,program);
    const vals=m.doctrine.floors.map(()=>zero),todo=roots(m).map(s=>({s,pc:program.start,trace:[]}));
    let terminals=0,minRemaining=Infinity,maxTime=0;
    const tapes=includeTemporalTapes===true&&m.temporal?[]:null;
    while(todo.length){
      tick();const {s,pc,trace}=todo.pop(),f=follow(m,program,ports,s,pc,tick);
      if(f.bad)return {status:'original-arrangement-rejected',reason:f.bad,trace,
         ...(f.witness?{witness:f.witness}:{})};
      if(f.done){
         ++terminals;vals[s.g]=add(vals[s.g],mul(s.mass,Q(m.doctrine.score(s.x))));
         if(tapes)tapes.push(s.tape);
         maxTime=Math.max(maxTime,s.x.time);minRemaining=Math.min(minRemaining,s.x.remaining);continue;
      }
      for(const h of f.next){
         const path=trace.concat(h.trail);
         if(h.bad)return {status:'original-arrangement-rejected',reason:h.bad,trace:path};
         todo.push({s:h,pc:h.pc,trace:path});
      }
    }
    const ok=vals.every((v,i)=>cmp(v,Q(m.doctrine.floors[i]))>=0n);
    return {status:ok?'original-arrangement-verified':'original-arrangement-floor-missed',
       value:vals.map(show),terminals,minRemaining,maxTime,
       ...(ok&&tapes?{qualifiedTemporalTapes:{clauses:m.temporal.clauses,width:m.temporal.coordinates.length,tapes}}:{})};
 });
}
export function checkArrangement(job,artifact,options){
 return checked(()=>{
   require(artifact?.program&&digest(artifact.manifest??null)===digest(manifest(job,artifact.program)),
    'stale original layout, authority, resource law, specification or image','stale-arrangement-artifact');
   return checkOriginalArrangement(job,artifact.program,options);
 });
}
export function runArrangement(job,artifact,options={}){
 const check=checkArrangement(job,artifact,options);
 if(check.status!=='original-arrangement-verified')return {status:'refused-before-native-arrangement-dispatch',check};
 return checked(()=>{
   const m=readJob(job),program=artifact.program,ports=validImage(m,program),tick=meter(options.budget);
   const selected=options.choices??[];require(Array.isArray(selected)&&selected.every(v=>Number.isSafeInteger(v)&&v>=0),'bad reference choices');
   let i=0;const take=xs=>{
      const x=xs[xs.length===1?0:selected[i++]??0];
      require(x,'choice outside original support','invalid-original-arrangement-run');return x;
   };
   let s=take(roots(m)),pc=program.start;const trace=[];
   for(;;){
     const f=follow(m,program,ports,s,pc,tick);
     require(!f.bad,'independently checked original premises changed');
     if(f.done)return {status:'original-arrangement-settled',trace,x:s.x,mass:show(s.mass)};
     const h=take(f.next);require(!h.bad,'original arrangement refused during reference run');
     trace.push({kind:'issued',address:f.port,time:s.x.time},...h.trail);
     s=h;pc=h.pc;
   }
 });
}
// Flat direct comparator. Optional uniformAt forces the SAME command at
// one authored cut across all histories, not one outcome chosen per state.
export function compareOriginalPolicies(job,{uniformAt,budget}={}){
 return checked(()=>{
   const M=readJob(job),tick=meter(budget??2_000_000);
   require(M.doctrine.floors.length===1,'comparison uses separate one-population scalar values','unsupported-arrangement-comparator');
   require(uniformAt===undefined||Number.isSafeInteger(uniformAt)&&uniformAt>=0&&uniformAt<M.menus.length,'bad static decision index');
   let trials=0;
   function optimize(chosen){
     function V(ls){
       tick();
       if(!ls.every(s=>M.safe(s.x)))return null;
       const i=ls[0].phase;
       if(i===M.menus.length)return ls.every(s=>M.doctrine.done(s.x)&&terminalTemporal(M,s,tick)?.status!=='bad-prefix')?
          ls.reduce((v,s)=>add(v,mul(s.mass,Q(M.doctrine.score(s.x)))),zero):null;
       let best=null;
       for(const a of chosen!==undefined&&i===uniformAt?[chosen]:M.menus[i]){
         ++trials;const ys=ls.flatMap(s=>sourceStep(M,s,a,tick)),groups=new Map();
         if(ys.some(s=>s.bad))continue;
         for(const h of ys){
           const k=JSON.stringify(h.visible);if(!groups.has(k))groups.set(k,[]);groups.get(k).push(h);
         }
         let sum=zero;
         for(const hs of groups.values()){const next=V(hs);if(next===null){sum=null;break;}sum=add(sum,next);}
         if(sum!==null&&(best===null||cmp(sum,best)>0n))best=sum;
       }
       return best;
     }
     const val=V(roots(M));return val===null?null:show(val);
   }
   const adaptive=optimize(undefined);
   const uniform=uniformAt===undefined?null:Object.fromEntries(M.menus[uniformAt].map(a=>[a,optimize(a)]));
   return {status:'direct-original-arrangement-comparison',adaptive,uniform,trials};
 });
}
