import {add,zero,cmp,parse,show,sub,flow} from '../interruptible-hybrid/source.mjs';
import {exact,need,same} from '../timed-open-capabilities/race.mjs';
import {deriveTimedBoundary,checkDerivedBoundary} from '../derived-timed-interfaces/residual.mjs';
import {FORMAT,read,cap,key,meter,one,total,digest} from '../stochastic-interruptible-interaction/law.mjs';

export const SOURCE='quantitative-timed-interface-source/v1';
export const GRAPH='quantitative-timed-interface/v1';
const ARTIFACT='checked-quantitative-timed-interface/v1';
const own=(x,k)=>Object.hasOwn(x,k);
const nat=n=>Number.isSafeInteger(n)&&n>=0;
function profile(source){
 const opt=['transient','modeMap'].filter(k=>own(source,k));
 need(exact(source,['format','native','lower','chance','retained',...opt])&&source.format===SOURCE,'supply native plant, lower program, retention and stochastic law');
 const kept=source.retained,n=source.native.race.plant.initial[0].x.length;
 need(Array.isArray(kept)&&kept.length>0&&new Set(kept).size===kept.length&&kept.every(i=>nat(i)&&i<n),'bad native retention indices');
 const transient=source.transient??kept;
 need(Array.isArray(transient)&&transient.length>0&&new Set(transient).size===transient.length&&transient.every(i=>kept.includes(i)),'bad transient coordinate selection');
 const modes=Object.keys(source.native.race.plant.modes).sort();
 const modeMap=source.modeMap??Object.fromEntries(modes.map(q=>[q,q]));
 need(exact(modeMap,modes)&&Object.values(modeMap).every(q=>typeof q==='string'&&/^[A-Za-z][A-Za-z0-9._-]*$/.test(q)),'bad retained phase map');
 return {n,kept,transient,indices:transient.map(i=>kept.indexOf(i)),modes,modeMap};
}
export function originalJob(source,request){
 const {kept,transient,n,modes,modeMap}=profile(source);
 const native=structuredClone(source.native),lift=(ks,h)=>{
   need(exact(h,['a','b'])&&Array.isArray(h.a)&&h.a.length===ks.length,'wrong requirement coordinate dimension');
   const a=Array(n).fill('0');ks.forEach((k,i)=>a[k]=h.a[i]);return {a,b:h.b};
 };
 if(request)native.race.specification.invariant.push(...request.invariant.map(h=>lift(transient,h)));
 const mission=request?{modes:modes.filter(q=>request.modes.includes(modeMap[q])),
      predicates:request.predicates.map(h=>lift(kept,h)),floor:request.floor}
   :{modes,predicates:[],floor:'0'};
 return {format:FORMAT,native,lower:source.lower,chance:source.chance,mission};
}
const supportJob=source=>({format:'derive-timed-boundary/v1',native:source.native,lower:source.lower,retained:source.retained});
const project=(indices,x)=>indices.map(i=>show(x[i]));
function harvest(source,tick){
 const j=originalJob(source),m=read(j),kept=source.retained;
 const wire=t=>t===null?null:[t[0],show(t[1])];
 function color(s){
   const {n}=s,f=n.frame;
   return {at:show(f.now),mode:f.q,entered:show(f.entered),x:project(kept,f.y),clientWake:n.wake==='client',
       observation:n.wake==='client'?(n.view??'start'):null,menu:n.wake==='client'?m.menu(s):[],
       stopped:f.stopped,timer:wire(f.expiry),pending:wire(f.pending),timerOwner:n.timerOwner,pendingOwner:n.pendingOwner,
       mail:f.mail.map(([r,t])=>[r,show(t)])};
 }
 const nodes=[],by=new Map();
 function addState(s){
   tick();const k=key(s);
   if(!by.has(k)){by.set(k,nodes.length);nodes.push({s,color:color(s),arcs:[]});}
   return by.get(k);
 }
 const roots=m.initial.map(({s,p})=>({to:addState(s),p:show(p)}));
 for(const n of nodes){
   const {s,arcs}=n,f=s.n.frame,active=s.n.wake==='client';tick();
   for(const input of active?m.menu(s):[null]){
     const edges=m.step(s,input);
     need(edges.length>0&&cmp(total(edges.map(e=>e.p)),one)===0,'conditional native row is not total');
     for(const e of edges){
        tick();
        const dt=sub(parse(e.event.at),f.now);
        const y=flow(f.y,m.ctx.j.modes[f.q].v,dt),pre=project(kept,y);
        const cut={input,effect:e.event,dt:show(dt),pre,p:show(e.p)};
        if(e.bad)arcs.push({...cut,bad:e.bad});
        else if(own(e,'terminal')){
          // The neutral law only signals physical deadline settlement. The
          // deadline has no reset; reconstruct the actual end from its flow.
          const terminal=color({...s,n:{...s.n,frame:{...f,now:parse(e.event.at),y}}});
          arcs.push({...cut,settled:terminal});
        }else arcs.push({...cut,to:addState(e.s)});
     }
   }
 }
 return {roots,nodes:nodes.map(({color,arcs})=>({color,arcs}))};
}
// Use the independent support compiler's actual checked boundary, not an
// unverified timing declaration. A positive weighted branch must be covered.
// The weighted check below still uses full original probabilities.
function coverage(raw,support,tick){
 const memo=new Map(),busy=new Set();
 function related(i,j){
   tick();const name=i+':'+j;
   if(memo.has(name))return memo.get(name);
   if(!same(raw.nodes[i].color,support.nodes[j].color))return false;
   need(!busy.has(name),'cyclic finite-horizon support comparison');busy.add(name);
   const a=raw.nodes[i].arcs,b=support.nodes[j].arcs;
   const holds=a.every(e=>b.some(f=>{
     if(!same(e.input,f.input))return false;
     // Refusal is a marked loss, not a claim about an undefined post-state.
     if(e.bad||f.bad)return !!e.bad&&!!f.bad;
     if(!same(e.effect,f.effect)||!same(e.pre,f.pre)||e.dt!==f.dt)return false;
     return own(e,'to')?own(f,'to')&&related(e.to,f.to):
        !own(f,'to')&&same(e.settled,f.settled);
   }));
   busy.delete(name);memo.set(name,holds);return holds;
 }
 need(raw.roots.every(r=>support.roots.some(j=>related(r.to,j))),
     'positive joint law does not realize the checked timed support boundary');
}
function partition(keys){
 const ids=new Map();return keys.map(k=>{if(!ids.has(k))ids.set(k,ids.size);return ids.get(k);});
}
function aggregate(terms,classes){
 const m=new Map();
 for(const {p,...a} of terms){
   const row=own(a,'to')?{...a,to:classes[a.to]}:a,k=key(row),old=m.get(k);
   m.set(k,{row,p:add(old?.p??zero,parse(p))});
 }
 return [...m.keys()].sort().map(k=>{const {row,p}=m.get(k);return {...row,p:show(p)};});
}
function refine(raw,tick,weighted=true){
 let classes=partition(raw.nodes.map(x=>key(x.color)));
 while(true){
   const more=partition(raw.nodes.map((x,i)=>{tick();const arcs=aggregate(x.arcs,classes);
   return key([classes[i],weighted?arcs:[...new Set(arcs.map(({p,...a})=>key(a)))].sort()]);}));
   if(same(more,classes))return classes;
   classes=more;
 }
}
function checkClasses(raw,classes,tick){
 const count=new Set(classes).size,nodes=[];
 need(Array.isArray(classes)&&classes.length===raw.nodes.length&&classes.every(i=>nat(i)&&i<count),'invalid total quotient map');
 raw.nodes.forEach((x,i)=>{
   tick();
   const j=classes[i],data={color:x.color,arcs:aggregate(x.arcs,classes)};
   if(nodes[j])need(same(nodes[j],data),'classes do not preserve input-conditioned joint timed probabilities');
   else nodes[j]=data;
 });
 return {nodes,roots:aggregate(raw.roots,classes)};
}
function present(source,support,raw){
 const {transient,indices,modeMap}=profile(source);
 const {deadline,dimension,clientClock,addresses}=support,flow={};
 const pick=x=>indices.map(i=>x[i]);
 for(const [q,v] of Object.entries(support.flow)){
   const k=modeMap[q],p=pick(v);
   if(own(flow,k))need(same(flow[k],p),'retained-phase flow laws differ');
   else flow[k]=p;
 }
 const modes=Object.keys(flow).sort();
 const meta={format:GRAPH,deadline,dimension,transientDimension:transient.length,modes,clientClock,addresses,flow};
 const nodes=raw.nodes.map(({color,arcs})=>({
    color:{...color,mode:modeMap[color.mode],x:pick(color.x)},
    arcs:arcs.map(e=>({...e,pre:pick(e.pre),...(e.settled?{settled:{...e.settled,mode:modeMap[e.settled.mode]}}:{})}))
 }));
 return {meta,raw:{nodes,roots:raw.roots}};
}
export function deriveQuantitativeBoundary(source,options){
 return cap(()=>{
   const r=deriveTimedBoundary(supportJob(source),options);
   if(r.status!=='derived-timed-boundary')return r;
   const support=r.artifact,tick=meter(options),raw=harvest(source,tick);
   coverage(raw,support.boundary,tick);
   const shown=present(source,support.boundary,raw);
   const classes=options?.minimize===false?raw.nodes.map((_,i)=>i):refine(shown.raw,tick);
   const boundary={...shown.meta,...checkClasses(shown.raw,classes,tick)};
   const artifact={format:ARTIFACT,source:digest(source),support,classes,boundary};
   const checked=checkQuantitativeBoundary(source,artifact,options);
   return checked.status==='checked-quantitative-boundary'?{status:'derived-quantitative-boundary',artifact,checked}:checked;
 });
}
export function checkQuantitativeBoundary(source,artifact,options){
 return cap(()=>{
   need(exact(artifact,['format','source','support','classes','boundary'])&&artifact.format===ARTIFACT&&
       artifact.source===digest(source),'stale quantitative boundary source');
   const s=checkDerivedBoundary(supportJob(source),artifact.support,options);
   need(s.status==='checked-timed-residual',s.reason??'timed support evidence rejected');
   const tick=meter(options),raw=harvest(source,tick),support=artifact.support.boundary;
   coverage(raw,support,tick);
   const shown=present(source,support,raw);
   const B={...shown.meta,...checkClasses(shown.raw,artifact.classes,tick)};
   need(same(B,artifact.boundary),'quantitative summary omitted, invented, or reweighted an input-conditioned atom');
   return {status:'checked-quantitative-boundary',nativeStates:raw.nodes.length,
     boundaryStates:B.nodes.length,supportStates:s.boundaryStates,
     equallyLabelledSupportStates:new Set(refine(shown.raw,tick,false)).size,identity:digest(B)};
 },'quantitative-boundary-evidence-rejected');
}
