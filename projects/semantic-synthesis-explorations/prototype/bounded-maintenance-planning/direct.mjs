// Independent original-law comparator and reference host. State is a tuple
// of local components; this module never imports the product compiler or
// calls the original shared race. Only exact arithmetic/source typing is
// shared. Compare first hits and time-compatible local updates directly.
import {zero,add,sub,mul,div,cmp,dot,show,observation} from '../interruptible-hybrid/source.mjs';
import {localSource,need,meter,cap,stable,PROGRAM} from './product.mjs';
const same=(a,b)=>stable(a)===stable(b);
const own=(x,k)=>Object.hasOwn(x,k);
const shift=(x,v,d)=>x.map((z,j)=>add(z,mul(v[j],d)));
const applies=(test,x)=>cmp(dot(test.a,x),test.b)>=0;
const reset=(x,r)=>r?r.rows.map((a,j)=>add(r.bias[j],dot(a,x))):x;
export function directModel(M){
 const initial=M.states.map(c=>({c,i:0,t:zero,pending:null,mail:[],wake:'client',label:null,view:null,stopped:false}));
 const menu=s=>s.label===null?M.start:M.routes.get(s.label).grant;
 const invalid=(reason,event)=>({bad:reason,event});
 const tag=(s,kind,rest={})=>({kind,at:show(s.t),...rest});
 const failure=(s,when)=>{
   const i=s.c.findIndex((u,j)=>!M.components[j].inv.every(h=>applies(h,u.x)));
   return i<0?null:invalid('portfolio invariant violated '+when,tag(s,'safety',{component:M.components[i].id,
     occupied:s.pending?.op??null,routeIndex:s.i}));
 };
 const accepted=s=>s.i===M.positions.length-1&&M.goals.every(g=>applies(g,s.c[g.i].x));
 const frame=(s,event)=>({s,event});
 const released=s=>({...s,wake:null,label:null,view:null});
 function report(s,label,event){
   if(label===null)return [frame(s,event)];
   return M.routes.get(label).delays.map(t=>frame(t===null?s:{...s,mail:[...s.mail,{label,at:add(s.t,t)}]},event));
 }
 function step(s,act=null){
   const bad=failure(s,'at a cut');if(bad)return [bad];
   if(s.wake==='provider'){
     if(s.pending||s.mail.length||!accepted(s)||s.stopped)
       return [invalid('finish before physical settled goal',tag(s,'finish'))];
     return [frame({...released(s),stopped:true},tag(s,'finish'))];
   }
   if(s.wake==='client'){
     if(s.stopped||!menu(s).some(a=>same(a,act)))return [invalid('command outside actual local grant',tag(s,'refusal'))];
     if(act[0]==='wait')return [frame(released(s),tag(s,'wait'))];
     const op=act[1],event=tag(s,'dispatch',{op,address:M.ports[op],routeIndex:s.i});
     if(s.pending)return [invalid('single operator already occupied',event)];
     const local=M.components[M.positions[s.i]],times=op==='move'?M.legs[s.i]:local.service[op].latencies;
     // The native interpreter receives a physical denial when a syntactic
     // move is attempted beyond the furnished route.
     if(!times)return [invalid('no supplied next route leg',event)];
     return times.map(t=>frame({...released(s),pending:{op,due:add(s.t,t)}},event));
   }
   const candidates=[];
   for(const [i,u] of s.c.entries()){
      const m=M.components[i].modes[u.q];
      for(const [j,g] of m.edges.entries()){
        const miss=sub(g.b,dot(g.a,u.x)),v=dot(g.a,m.v);
        if(cmp(miss,zero)<=0)candidates.push({kind:'guard',at:s.t,i,j});
        else if(cmp(v,zero)>0)candidates.push({kind:'guard',at:add(s.t,div(miss,v)),i,j});
      }
   }
   if(s.pending)candidates.push({kind:'commit',at:s.pending.due});
   s.mail.forEach((m,i)=>candidates.push({kind:'deliver',at:m.at,i}));
   let time=M.deadline;
   for(const c of candidates)if(cmp(c.at,time)<0)time=c.at;
   const delta=sub(time,s.t);need(cmp(delta,zero)>=0,'original physical clock went backward');
   const f={...s,t:time,c:s.c.map((u,j)=>({...u,x:shift(u.x,M.components[j].modes[u.q].v,delta)}))};
   const exhausted=failure(f,'during elapsed physical flow');if(exhausted)return [exhausted];
   const tied=candidates.filter(c=>cmp(c.at,time)===0);
   if(!tied.length){
      const e=tag(f,'deadline');
      return f.stopped&&accepted(f)&&!f.pending&&!f.mail.length?[{s:f,event:e,complete:true}]:
        [invalid('unsettled service at the physical deadline',e)];
   }
   const classes=new Set(M.orders.map(order=>order.find(k=>tied.some(c=>c.kind===k))));
   return tied.filter(c=>classes.has(c.kind)).flatMap(e=>{
       if(e.kind==='deliver'){
          const m=f.mail[e.i],r=M.routes.get(m.label),mail=f.mail.filter((_,j)=>j!==e.i);
          const next={...f,mail};
          if(!f.stopped){next.wake=r.owner;next.label=m.label;next.view=observation({clock:r.owner==='client'?M.clock:'none'},m.label,time);}
          return [frame(next,tag(f,'deliver',{label:m.label,routeIndex:f.i,occupied:f.pending?.op??null}))];
       }
       if(e.kind==='guard'){
          const u=f.c[e.i],C=M.components[e.i],g=C.modes[u.q].edges[e.j],c=f.c.slice();
          c[e.i]={q:g.to,x:reset(u.x,g.r)};
          const next={...f,c},bad=failure(next,'after autonomous reset');
          return bad?[bad]:report(next,g.report,tag(f,'guard',{component:C.id,occupied:f.pending?.op??null,routeIndex:f.i}));
       }
       const op=f.pending.op, cleared={...f,pending:null},event=tag(f,'commit',{op,address:M.ports[op],routeIndex:f.i});
       if(op==='move'){
          if(f.i>=M.legs.length)return [invalid('no supplied next route leg',event)];
          return report({...cleared,i:f.i+1},'arrival',event);
       }
       const j=M.positions[f.i],C=M.components[j],u=f.c[j],g=C.service[op].cases[u.q];
       if(!g||!g.require.every(h=>applies(h,u.x)))return [invalid('service precondition fails at original commit',event)];
       const c=f.c.slice();c[j]={q:g.to,x:reset(u.x,g.r)};
       const next={...cleared,c},bad=failure(next,'after service reset');
       return bad?[bad]:report(next,g.report,{...event,component:C.id});
   });
 }
 return {initial,menu,step,choices:M.choices};
}
function after(program,pc,x){
 if(x.s.wake!=='client'||x.s.view===null)return pc;
 const on=program.rows[pc].on;return own(on,x.s.view)?on[x.s.view]:null;
}
function valid(M,p){
 const idx=i=>Number.isSafeInteger(i)&&i>=0&&i<p.rows.length;
 need(p?.format===PROGRAM&&p.role==='client'&&Array.isArray(p.rows)&&p.rows.length&&idx(p.initial),'bad emitted maintenance image');
 need(p.rows.every(r=>M.choices.some(a=>same(a,r.act))&&r.on&&typeof r.on==='object'&&!Array.isArray(r.on)&&
     Object.values(r.on).every(idx)),'bad emitted instruction or branch');
}
function audit(M,p,tick){
 valid(M,p);
 const stack=M.initial.map(s=>({s,pc:p.initial,path:[]})),seen=new Set();let completed=0;
 while(stack.length){
   const {s,pc,path}=stack.pop(),k=stable([s,pc]);tick();
   if(seen.has(k))continue;seen.add(k);
   for(const e of M.step(s,s.wake==='client'?p.rows[pc].act:null)){
      const trace=[...path,e.event];
      if(e.bad)return {status:'native-maintenance-rejected',reason:e.bad,trace};
      if(e.complete){completed++;continue;}
      const n=after(p,pc,e);
      if(n===null)return {status:'native-maintenance-rejected',reason:'missing original addressed report branch',trace};
      stack.push({s:e.s,pc:n,path:trace});
   }
 }
 need(completed>0,'no original successful terminal');
 return {status:'native-maintenance-verified',prefixes:seen.size,terminals:completed};
}
export function checkMaintenanceImage(source,image,options){
 return cap(()=>audit(directModel(localSource(source)),image,meter(options)),'native-maintenance-rejected');
}
export function directPolicies(source,options){
 return cap(()=>{
   const M=directModel(localSource(source)),tick=meter(options);let trials=0;
   function close(stack){
      const hits=new Map();let complete=false;
      while(stack.length){
         tick();const x=stack.pop();if(x.bad)return null;
         if(x.complete){complete=true;continue;}
         if(x.s.wake==='client'){
           const k=x.s.view??'start';
           if(!hits.has(k))hits.set(k,[]);hits.get(k).push(x.s);
         }else stack.push(...M.step(x.s));
      }
      return {hits,complete};
   }
   // Direct exhaustive causal policy-tree search, not the product solver.
   // No latent state picks an action inside a common observation branch.
   function wins(states){
      tick();const unique=[...new Map(states.map(s=>[stable(s),s])).values()];
      for(const a of M.choices){
         trials++;if(!unique.every(s=>M.menu(s).some(b=>same(a,b))))continue;
         const next=close(unique.flatMap(s=>M.step(s,a)));
         if(next&&(next.complete||next.hits.size)&&[...next.hits.values()].every(wins))return true;
      }
      return false;
   }
   return {status:'direct-maintenance-comparison',winning:wins(M.initial),trials};
 });
}
export function directRun(source,p,options={}){
 const verified=checkMaintenanceImage(source,p,options);
 if(verified.status!=='native-maintenance-verified')return {status:'refused-before-dispatch',verified};
 return cap(()=>{
   const M=directModel(localSource(source)),tick=meter(options),schedule=options.schedule??[],trace=[];
   need(Array.isArray(schedule)&&schedule.every(i=>Number.isSafeInteger(i)&&i>=0),'bad reference support schedule');
   let i=0,pc=p.initial;
   const take=ys=>ys.length===1?ys[0]:ys[schedule[i++]??0];
   let s=take(M.initial);need(s,'invalid native entry choice');
   for(;;){
      tick();const e=take(M.step(s,s.wake==='client'?p.rows[pc].act:null));
      need(e&&!e.bad,'invalid native support choice after dispatch');
      trace.push(e.event);
      if(e.complete)return {status:'native-maintenance-completed',time:show(e.s.t),trace,
        final:Object.fromEntries(localSource(source).components.map((k,j)=>[k.id,e.s.c[j].x.map(show)]))};
      pc=after(p,pc,e);need(pc!==null,'verified branch disappeared');s=e.s;
   }
 });
}
