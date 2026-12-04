// Independent native closure: absolute transition and trigger dates,
// original local flows, and an age-indexed visited cut. This module has
// no dependency on the search residual, callback summaries or solver.
import {add,cmp,mul,satisfies,show,sub} from '../interruptible-hybrid/source.mjs';
import {meter} from '../recurring-maintenance-synthesis/source.mjs';
import {exact,need,outcome,physicalAtom,PROGRAM,readJob,stable} from './source.mjs';

const own=(x,k)=>Object.hasOwn(x,k);
function validate(M,p){
 const index=x=>Number.isSafeInteger(x)&&x>=0&&x<p.rows.length;
 need(exact(p,['format','role','initial','rows'])&&p.format===PROGRAM&&p.role==='client'&&
   Array.isArray(p.rows)&&Object.keys(p.rows).length===p.rows.length&&index(p.initial),'invalid native temporal program');
 need(p.rows.every(row=>exact(row,['act','on'])&&M.choices.some(x=>stable(row.act)===stable(x))&&
   row.on&&typeof row.on==='object'&&!Array.isArray(row.on)&&Object.values(row.on).every(index)),
   'invalid original callback instruction');
}
function proved(rule,ev){
 if(rule.kind!==ev.kind)return false;
 return Object.entries(rule).every(([key,v])=>ev[key]===v);
}
function trace(link,event){
 const path=[event];for(let p=link;p;p=p.parent)path.push(p.event);
 return path.reverse();
}
function failure(link,e,witness){
 return {status:'original-temporal-duty-rejected',reason:witness.reason,witness,trace:trace(link,e.event)};
}
// Keep absolute dates while taking a step; discard only during indexing.
function update(J,current,pending,e,tick){
 const {L,R,coordinates}=J,M=L.M,t=e.s.at,at=current.at,elapsed=sub(t,at);
 const approved=e.s.c.map(c=>c.x);
 const pre=current.c.map((u,i)=>u.x.map((x,j)=>add(x,mul(elapsed,M.components[i].modes[u.q].v[j]))));
 const begin=coordinates.map(([i,j])=>current.c[i].x[j]);
 const left=coordinates.map(([i,j])=>pre[i][j]),after=coordinates.map(([i,j])=>approved[i][j]);
 const tag=physicalAtom(M,e),next=[];
 for(const [i,rule] of R.entries()){
    const remaining=[];
    for(const started of pending[i]){
       tick();const age=sub(t,started);
       const why=(reason,place,instant=t)=>({rule:rule.id,since:show(started),at:show(instant),place,reason});
       const deadline=add(started,rule.max);
       if(cmp(t,deadline)>0)return {bad:why('response-window-closed','past-closed-deadline',deadline)};
       if(!satisfies(rule.safe,begin)||!satisfies(rule.safe,left))
          return {bad:why('unsafe-while-pending','native-span-to-left-limit')};
       if(cmp(age,rule.min)<0||!proved(rule.response,tag)){
          if(!satisfies(rule.safe,after))return {bad:why('unsafe-while-pending','native-post-effect')};
          remaining.push(started);
       }
    }
    if(proved(rule.trigger,tag)){
      if(!satisfies(rule.safe,after))return {bad:{rule:rule.id,since:show(t),reason:'unsafe-after-trigger',
        at:show(t),place:'native-post-effect'}};
      if(!remaining.some(date=>cmp(t,date)===0))remaining.push(t);
    }
    next.push(remaining);
 }
 return {next};
}
export function checkTemporalOriginal(job,program,options={}){
 return outcome(()=>{
   const J=readJob(job),{L,R}=J,{M,N}=L,tick=meter(options);
   validate(M,program);
   const nodes=[],keys=new Set(),seenKinds=new Set();let edges=0;
   function enter(s,pc,pending,history){
      const age=pending.map(ps=>ps.map(t=>sub(s.at,t)).sort(cmp));
      const k=stable([N.normalized(s),pc,age]);if(keys.has(k))return;
      keys.add(k);nodes.push({s,pc,pending,history});
   }
   for(const s of N.initial)enter(s,program.initial,R.map(()=>[]),null);
   for(const n of nodes){
      tick();const {s,pc,pending,history}=n,r=program.rows[pc];
      // No weighting or silent callback coarsening here. The other
      // independent original checker requires a bijective positive row,
      // proving this actual support has not been removed by probabilities.
      const es=N.all(s,s.offered===null?null:r.act);
      need(es.length,'empty maximal native continuation');
      for(const e of es){
         tick();++edges;seenKinds.add(e.event.kind);
         if(e.bad)return failure(history,e,{reason:e.bad,place:'original-supported-native-event'});
         const q=update(J,s,pending,e,tick);
         if(q.bad)return failure(history,e,q.bad);
         const next=e.s.seen===null?pc:own(r.on,e.s.seen)?r.on[e.s.seen]:null;
         if(next===null)return failure(history,e,{reason:'missing branch for actual controller report',at:e.event.at});
         enter(e.s,next,q.next,{parent:history,event:e.event});
      }
   }
   // This graph certifies all finite prefixes. The separately required
   // original physical-progress result closes the infinite-time reading.
   return {status:'original-temporal-prefix-closure',cuts:nodes.length,edges,
       ruleCount:R.length,nativeEvents:[...seenKinds].sort()};
 },'original-recurrent-temporal-invalid');
}
