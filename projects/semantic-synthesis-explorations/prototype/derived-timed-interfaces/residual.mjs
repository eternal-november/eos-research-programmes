import {Budget, Unsupported, counted, parse, show, sub, flow as affineFlow} from '../interruptible-hybrid/source.mjs';
import {readBoundary, entries, advance, menu, need, exact, same, stable, digest} from '../timed-open-capabilities/race.mjs';
import {proveRationalReduct, checkRationalReduct} from '../theory-transport/rational-reduct.mjs';

export const KIND='derived-timed-boundary/v1';
export const SOURCE='derive-timed-boundary/v1';
export const PROGRAM='addressed-timed-handler/v1';
export const ARTIFACT='checked-derived-timed-boundary/v1';
const own=(x,k)=>Object.hasOwn(x,k);
const nat=n=>Number.isSafeInteger(n)&&n>=0;
const minus=x=>x==='0'?'0':x.startsWith('-')?x.slice(1):'-'+x;
export const cap=(work,negative='derived-timed-unresolved')=>{
 try{return work();}catch(e){
   if(e instanceof Budget||e instanceof Unsupported)return {status:'derived-timed-unresolved',reason:e.message};
   return {status:negative,reason:e.message};
 }
};
export const meter=options=>counted(options?.budget??1_000_000).tick;

export function readSource(source){
 need(exact(source,['format','native','lower','retained'])&&source.format===SOURCE,'expected supplied native world, addressed split and lower program');
 const ctx=readBoundary(source.native),kept=source.retained,lower=source.lower;
 need(Array.isArray(kept)&&kept.length>0&&new Set(kept).size===kept.length&&kept.every(i=>nat(i)&&i<ctx.size),'invalid retained coordinates');
 need(ctx.size<=8,'checked symbolic affine reduct supports at most eight native coordinates');
 const index=i=>nat(i)&&i<lower.rows.length;
 need(exact(lower,['format','role','initial','rows'])&&lower.format===PROGRAM&&lower.role==='provider'&&
    Array.isArray(lower.rows)&&lower.rows.length>0&&index(lower.initial),'invalid lower handler image');
 const declared=[ctx.host.provider.start,...Object.values(ctx.host.provider.reports)].flat();
 for(const r of lower.rows)
   need(exact(r,['act','on'])&&declared.some(a=>same(a,r.act))&&r.on&&typeof r.on==='object'&&!Array.isArray(r.on)&&Object.values(r.on).every(index),
      'invalid lower host instruction');
 return {ctx,kept,lower};
}
function slice(v,mode){
 // A symbolic flow graph; u is elapsed physical duration, not a port or a
 // runtime clock. Native urgent event selection is checked separately.
 const n=v.length, rows=[];
 for(let i=0;i<n;i++){
   const c=Array(2*n+2).fill('0');c[i]='1';c[n]=v[i];c[n+i+1]='-1';
   rows.push({coef:c,bound:'0',strict:false},{coef:c.map(minus),bound:'0',strict:false});
 }
 rows.push({coef:Array.from({length:2*n+2},(_,i)=>i===n?'-1':'0'),bound:'0',strict:false});
 return {kind:'rational-feedback',world:{state:n,initial:[[]],steps:[[rows]]},
   target:{report:1,argument:1,addresses:['trajectory/'+mode],allowed:[[[]]]},specification:{safe:[[[]]],goal:[[]]}};
}
function flows(input,witnesses){
 const {ctx,kept}=input, modes=Object.keys(ctx.j.modes).sort();
 if(witnesses!==undefined)need(Array.isArray(witnesses)&&witnesses.length===modes.length,'missing flow reduct');
 const slices=[];
 const velocities=Object.fromEntries(modes.map((mode,i)=>{
   const v=ctx.j.modes[mode].v.map(show),p=kept.map(k=>v[k]),a=slice(v,mode),b=slice(p,mode);
   const derived=witnesses===undefined?proveRationalReduct(a,b,kept):null;
   const e=witnesses?.[i]??{mode,proof:derived};
   need(e?.mode===mode&&checkRationalReduct(a,b,kept,e.proof).status==='checked-theory-edge','unverified flow reduct at '+mode);
   slices.push(e);
   return [mode,p];
 }));
 return {velocities,slices};
}
// Use the checked #1526 trace interpreter without adding any local wake, timer
// or choice. Its full native prefix state and PC are analysis-private.
function harvest(input,velocities,tick){
 const {ctx,kept,lower}=input;
 const observed=s=>s.wake==='client'?(s.view??'start'):null;
 const project=x=>kept.map(k=>show(x[k]));
 const wire=t=>t===null?null:[t[0],show(t[1])];
 function color(s){
   const {frame:f}=s;
   return {at:show(f.now),mode:f.q,entered:show(f.entered),x:project(f.y),clientWake:s.wake==='client',
     observation:observed(s),menu:s.wake==='client'?menu(ctx,s):[],stopped:f.stopped,
     timer:wire(f.expiry),pending:wire(f.pending),timerOwner:s.timerOwner,pendingOwner:s.pendingOwner,
     mail:f.mail.map(([r,t])=>[r,show(t)])};
 }
 const nodes=[], ids=new Map();
 function add(s,pc){
   const k=stable([s,pc]);
   if(!ids.has(k)){tick();ids.set(k,nodes.length);nodes.push({s,pc,color:color(s),arcs:[]});}
   return ids.get(k);
 }
 const roots=[...new Set(entries(ctx).map(s=>add(s,lower.initial)))];
 for(let n=0;n<nodes.length;n++){
   const {s,pc,arcs}=nodes[n];tick();
   const choices=s.wake==='client'?menu(ctx,s):[s.wake==='provider'?lower.rows[pc].act:null];
   for(const a of choices){
     const outcomes=advance(ctx,s,a), input=s.wake==='client'?a:null;
     need(outcomes.length>0,'native law unexpectedly has no primitive outcome');
     for(const t of outcomes){
       tick();
       const effect=t.token??{at:show(s.frame.now),kind:'refusal',issuer:s.wake,act:a};
       const d=sub(parse(effect.at),s.frame.now);
       const pre=affineFlow(kept.map(k=>s.frame.y[k]),velocities[s.frame.q].map(x=>parse(x)),d).map(show);
       const cut={dt:show(d),pre,effect};
       if(t.bad){arcs.push({input,...cut,bad:t.bad});continue;}
       const c=color(t.next);
       if(t.complete){arcs.push({input,...cut,settled:c});continue;}
       let np=pc;
       if(t.next.wake==='provider'&&t.next.view!==null){
         if(!own(lower.rows[pc].on,t.next.view)){
           arcs.push({input,...cut,bad:'missing actual addressed report branch in the lower program'});continue;
         }
         np=lower.rows[pc].on[t.next.view];
       }
       arcs.push({input,...cut,to:add(t.next,np)});
     }
   }
 }
 return {roots,nodes:nodes.map(({color,arcs})=>({color,arcs}))};
}
function classesBy(keys){
 const key=new Map();
 return keys.map(k=>{if(!key.has(k))key.set(k,key.size);return key.get(k);});
}
function arcImage(arcs,classes){
 const m=new Map();
 for(const a of arcs) {
   const b=own(a,'to')?{...a,to:classes[a.to]}:{...a};
   m.set(stable(b),b);
 }
 return [...m.keys()].sort().map(k=>m.get(k));
}
function minimize(raw,tick){
 let c=classesBy(raw.nodes.map(n=>stable(n.color)));
 while(true){
   const next=classesBy(raw.nodes.map((n,i)=>{tick();return stable([c[i],arcImage(n.arcs,c)]);}));
   if(same(c,next))return c;
   c=next;
 }
}
function comparison(raw,classes,tick){
 need(Array.isArray(classes)&&classes.length===raw.nodes.length,'incomplete quotient fibre map');
 const nodes=[],used=new Set(classes);
 need(used.size>0&&classes.every(x=>nat(x)&&x<used.size),'noncanonical or empty quotient class');
 for(const [i,n] of raw.nodes.entries()){
   tick();
   const image={color:n.color,arcs:arcImage(n.arcs,classes)},cls=classes[i];
   if(nodes[cls]===undefined)nodes[cls]=image;
   else need(same(nodes[cls],image),'quotient identifies different authorities, views, timed effects or continuation support');
 }
 return {roots:[...new Set(raw.roots.map(i=>classes[i]))].sort((x,y)=>x-y),nodes};
}
const build=(ctx,body,velocities,dimension)=>({format:KIND,deadline:show(ctx.j.deadline),
 dimension,modes:Object.keys(ctx.j.modes).sort(),clientClock:ctx.host.client.clock,
 addresses:ctx.addresses,flow:velocities,...body});
export function deriveTimedBoundary(source,options){
 return cap(()=>{
   const tick=meter(options),s=readSource(source),{velocities,slices}=flows(s),raw=harvest(s,velocities,tick);
   const classes=options?.minimize===false?raw.nodes.map((_,i)=>i):minimize(raw,tick),body=comparison(raw,classes,tick);
   const boundary=build(s.ctx,body,velocities,s.kept.length);
   const artifact={format:ARTIFACT,source:digest(source),flowEvidence:slices,classes,boundary};
   const checked=checkDerivedBoundary(source,artifact,options);
   return checked.status==='checked-timed-residual'?{status:'derived-timed-boundary',artifact,checked}:checked;
 });
}
export function checkDerivedBoundary(source,artifact,options){
 return cap(()=>{
   need(exact(artifact,['format','source','flowEvidence','classes','boundary'])&&artifact.format===ARTIFACT&&artifact.source===digest(source),
       'stale or malformed derived-boundary certificate');
   const tick=meter(options),s=readSource(source),{velocities}=flows(s,artifact.flowEvidence),raw=harvest(s,velocities,tick);
   const checked=comparison(raw,artifact.classes,tick);
   need(same(build(s.ctx,checked,velocities,s.kept.length),artifact.boundary),'derived boundary omits or invents a native branch, entry or grant');
   return {status:'checked-timed-residual',nativeStates:raw.nodes.length,boundaryStates:checked.nodes.length,boundary:digest(artifact.boundary)};
 },'derived-boundary-evidence-rejected');
}
export {digest,stable,need,same};
