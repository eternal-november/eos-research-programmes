// Typed local source and its deterministic/adverse finite-support
// interconnection. Host scheduling uses the original addressed timed race.
import {parse,show,zero,rat,cmp,counted,Budget,Unsupported} from '../interruptible-hybrid/source.mjs';
import {advance,entries,menu,need,exact,stable,digest} from '../timed-open-capabilities/race.mjs';

export const FORMAT='bounded-maintenance/v1';
export const PROGRAM='addressed-timed-handler/v1';
export const verbs=['wait','inspect','repair','move'];
const own=(x,k)=>Object.hasOwn(x,k),nat=n=>Number.isSafeInteger(n)&&n>=0;
const obj=x=>x&&typeof x==='object'&&!Array.isArray(x);
const ident=x=>typeof x==='string'&&/^[A-Za-z][A-Za-z0-9_-]{0,39}$/.test(x)&&!['constructor','prototype'].includes(x);
const tagged=(i,l)=>l===null?null:i+'.'+l;
export const cap=(work,err='maintenance-unresolved')=>{
 try{return work();}catch(e){return {status:e instanceof Budget||e instanceof Unsupported?'maintenance-unresolved':err,reason:e.message};}
};
export const meter=o=>counted(o?.budget??500_000).tick;
const finite=(xs,f,min=0)=>{
 need(Array.isArray(xs)&&Object.keys(xs).length===xs.length&&xs.length>=min,'expected dense finite array');return xs.map(f);
};
const scalar=x=>parse(x);
function dur(x,strict){
 const q=parse(x);need(cmp(q,zero)>=(strict?1:0),'invalid physical duration');return q;
}
const support=(xs,positive)=>finite(xs,x=>x===null&&!positive?null:dur(x,positive),1);
const moves=names=>{
 need(Array.isArray(names)&&names.length>0&&new Set(names).size===names.length&&names.every(x=>verbs.includes(x)),'invalid controller grant');
 return names.map(v=>v==='wait'?['wait']:['dispatch',v]);
};
const vector=(x,n)=>{const q=finite(x,scalar);need(q.length===n,'wrong local vector dimension');return q;};
function halfspace(h,n){
 need(exact(h,['a','b']),'expected affine halfspace');
 return {a:vector(h.a,n),b:parse(h.b)};
}
function resetMap(x,n){
 if(x===null)return null;
 need(exact(x,['matrix','bias'])&&Array.isArray(x.matrix)&&x.matrix.length===n,'invalid local affine reset');
 return {rows:x.matrix.map(v=>vector(v,n)),bias:vector(x.bias,n)};
}
function routeRule(r){
 need(exact(r,['owner','delays','grants'])&&['client','provider'].includes(r.owner),'bad addressed report declaration');
 need(r.owner==='client'||Array.isArray(r.grants)&&r.grants.length===0,'provider has fixed finish role');
 return {owner:r.owner,delays:support(r.delays,false),grant:r.owner==='client'?moves(r.grants):[['finish']]};
}
export function localSource(job){
 need(exact(job,['format','components','route','initial','target','mission'])&&job.format===FORMAT,'expected a local-law maintenance problem');
 const {route,initial,target,mission}=job;
 need(obj(job.components)&&Object.keys(job.components).length>0&&Object.keys(job.components).length<=12,'invalid number of component laws');
 const components=[],locations=new Map(),routes=new Map([['arrival',routeRule(target?.arrival)]]);
 need(routes.get('arrival').owner==='client','arrival must address the operator');
 let width=0;
 for(const [id,c] of Object.entries(job.components)){
   need(ident(id)&&exact(c,['width','modes','invariant','reports','service'])&&nat(c.width)&&c.width>0&&c.width<=8,'invalid component interface');
   const n=c.width,i=components.length;
   locations.set(id,i);
   need(obj(c.reports)&&obj(c.modes)&&Object.keys(c.modes).length>0&&exact(c.service,['inspect','repair']),'missing local reports, modes or service laws');
   for(const [l,r] of Object.entries(c.reports)){
     need(ident(l),'invalid local report name');routes.set(tagged(id,l),routeRule(r));
   }
   function mode(q){need(ident(q)&&own(c.modes,q),'unknown local mode '+q);return q;}
   function report(r){need(r===null||ident(r)&&own(c.reports,r),'unknown local report');return tagged(id,r);}
   const modes=Object.fromEntries(Object.entries(c.modes).map(([q,d])=>{
     need(ident(q)&&exact(d,['velocity','rank','edges'])&&nat(d.rank),'invalid local flow');
     return [q,{v:vector(d.velocity,n),rank:d.rank,edges:finite(d.edges,e=>{
       need(exact(e,['guard','to','reset','report']),'invalid local urgent guard');
       return {...halfspace(e.guard,n),to:mode(e.to),r:resetMap(e.reset,n),report:report(e.report)};
     })}];
   }));
   for(const [q,d] of Object.entries(modes))for(const e of d.edges)
     need(modes[e.to].rank<d.rank,'local instantaneous guard must strictly lower local rank: '+id+'.'+q);
   const service=Object.fromEntries(Object.entries(c.service).map(([op,s])=>{
     need(exact(s,['latencies','cases'])&&obj(s.cases),'bad local service law');
     const cases=Object.fromEntries(Object.entries(s.cases).map(([q,k])=>{
       mode(q);need(exact(k,['require','to','reset','report']),'bad service commit law');
       return [q,{require:finite(k.require,h=>halfspace(h,n)),to:mode(k.to),r:resetMap(k.reset,n),report:report(k.report)}];
     }));
     return [op,{latencies:support(s.latencies,true),cases}];
   }));
   components.push({id,i,n,offset:width,modes,service,inv:finite(c.invariant,x=>halfspace(x,n))});width+=n;
 }
 need(exact(route,['stations','legs'])&&Array.isArray(route.stations)&&route.stations.length>0&&route.stations.length<=24&&
   route.stations.every(id=>locations.has(id))&&Array.isArray(route.legs)&&route.legs.length===route.stations.length-1,
   'route and each successive travel duration must be supplied');
 const positions=route.stations.map(id=>locations.get(id)),legs=route.legs.map(ds=>support(ds,true));
 need(exact(target,['clock','orders','start','arrival','ports'])&&exact(target.ports,['move','inspect','repair'])&&
    new Set(Object.values(target.ports)).size===3&&Object.values(target.ports).every(x=>typeof x==='string'&&x.length>0),'invalid physical ports');
 const orders=finite(target.orders,r=>{
   need(Array.isArray(r)&&r.length===3&&r.slice().sort().join()==='commit,deliver,guard','invalid order of simultaneous physical events');return r;
 },1);
 const clock=['none','exact'].includes(target.clock)?target.clock:dur(target.clock,true);
 const start=moves(target.start);
 const states=finite(initial,a=>{
   need(exact(a,[...locations.keys()]),'supply each whole joint initial atom, not marginal lists');
   return components.map(c=>{
     const k=a[c.id];need(exact(k,['mode','x'])&&own(c.modes,k.mode),'bad initial local state');
     return {q:k.mode,x:vector(k.x,c.n)};
   });
 },1);
 need(exact(mission,['deadline','goals']),'supply the original physical deadline and endpoint requirements');
 const deadline=dur(mission.deadline,true);
 const goals=finite(mission.goals,k=>{
    need(exact(k,['component','a','b'])&&locations.has(k.component),'bad endpoint requirement');
    const i=locations.get(k.component);return {i,...halfspace({a:k.a,b:k.b},components[i].n)};
 });
 return {components,width,states,positions,legs,deadline,goals,routes,orders,clock,start,ports:target.ports,
   choices:verbs.map(v=>v==='wait'?['wait']:['dispatch',v])};
}
export function product(M){
 const code=(i,qs)=>JSON.stringify([i,...qs]),decode=q=>{const [i,...qs]=JSON.parse(q);return {i,qs};};
 const modes=new Map(),embed=(c,a)=>Array.from({length:M.width},(_,j)=>a[j-c.offset]??zero);
 const mulRank=qs=>qs.reduce((s,q,j)=>s+M.components[j].modes[q].rank,0);
 function changed(i,qs,k,mode){const r=qs.slice();r[k]=mode;return code(i,r);}
 const id=rat(1n),z=()=>Array(M.width).fill(zero);
 function lifted(c,r){
   if(r===null)return null;
   const matrix=Array.from({length:M.width},(_,k)=>Array.from({length:M.width},(_,j)=>k===j?id:zero));
   const bias=z();for(let k=0;k<c.n;k++){matrix[c.offset+k]=embed(c,r.rows[k]);bias[c.offset+k]=r.bias[k];}
   return {rows:matrix,bias};
 }
 function details(name){
   if(modes.has(name))return modes.get(name);
   const {i,qs}=decode(name);
   const m={rank:mulRank(qs),v:qs.flatMap((q,k)=>M.components[k].modes[q].v),edges:[]};
   qs.forEach((q,k)=>{
     const c=M.components[k];for(const e of c.modes[q].edges)
      m.edges.push({...e,a:embed(c,e.a),dwell:zero,to:changed(i,qs,k,e.to),r:lifted(c,e.r)});
   });
   modes.set(name,m);return m;
 }
 const qModes=new Proxy(Object.create(null),{get:(_,q)=>details(q)});
 const invariant=M.components.flatMap(c=>c.inv.map(h=>({...h,a:embed(c,h.a)})));
 const goalPredicates=M.goals.map(h=>({...h,a:embed(M.components[h.i],h.a)}));
 // #1523's goal uses an includes test. There is no need to enumerate the
 // product to check whether the authored operator is at the final station.
 const goalModes={includes:q=>decode(q).i===M.positions.length-1};
 const host={provider:{start:[['wait']],reports:{}},client:{start:M.start,reports:{}}};
 const owners=new Map();
 for(const [l,r] of M.routes){host[r.owner].reports[l]=r.grant;owners.set(l,r.owner);}
 const ctx={j:{modes:qModes,invariant,deadline:M.deadline,goalModes,goalPredicates,clock:'none',
       routes:Object.fromEntries([...M.routes].map(([l,r])=>[l,r.delays])),orders:M.orders,
       initial:M.states.map(s=>({mode:code(0,s.map(r=>r.q)),x:s.flatMap(r=>r.x)}))},
   host,owners,clocks:{provider:'none',client:M.clock},addresses:M.ports};
 function at(s){
   const {i,qs}=decode(s.frame.q),j=M.positions[i],C=M.components[j],q=qs[j],operations={},latencies={};
   const missing={from:[],require:[],to:s.frame.q,r:null,report:null};
   for(const op of ['inspect','repair']){
      const k=C.service[op],r=k.cases[q];
      operations[op]=r?{from:[s.frame.q],require:r.require.map(h=>({...h,a:embed(C,h.a)})),
       to:changed(i,qs,j,r.to),r:lifted(C,r.r),report:r.report}:missing;
      latencies[op]=k.latencies;
   }
   operations.move=i<M.legs.length?{from:[s.frame.q],require:[],to:code(i+1,qs),r:null,report:'arrival'}:missing;
   latencies.move=M.legs[i]??[id];
   return {...ctx,j:{...ctx.j,operations,latencies}};
 }
 function step(s,action=null){
   const ctxAt=at(s),a=s.wake==='provider'?(s.starting?['wait']:['finish']):action;
   if(s.wake==='client'&&a?.[1]==='move'&&decode(s.frame.q).i===M.legs.length)
     return [{bad:'no supplied next route leg'}];
   return advance(ctxAt,s,a);
 }
 return {initial:entries(ctx),step,menu:s=>menu(ctx,s),choices:M.choices,seenModes:()=>modes.size};
}
export {stable,digest,need,zero};
