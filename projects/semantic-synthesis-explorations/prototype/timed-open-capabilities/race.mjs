// Address the original #1523 primitives to two independent event handlers.
// No action or transition duration is supplied by the compiler.
import {source, stable, digest, observation, parse, show, cmp, zero, satisfies} from '../interruptible-hybrid/source.mjs';
import {nativeInitial, issueNative, stepNative} from '../interruptible-hybrid/native.mjs';
import {proveRationalReduct, checkRationalReduct} from '../theory-transport/rational-reduct.mjs';

export const roles=['provider','client'];
export const same=(x,y)=>stable(x)===stable(y);
export const need=(b,s)=>{if(!b)throw Error(s);};
export const exact=(o,ks)=>o&&typeof o==='object'&&!Array.isArray(o)&&same(Object.keys(o).sort(),ks.slice().sort());
const actKey=stable;
const allow=(xs,a)=>xs.some(x=>same(x,a));
export function readBoundary(boundary){
 need(exact(boundary,['format','race','host','addresses'])&&boundary.format==='timed-open-boundary/v1','expected timed open boundary');
 const {race,host,addresses}=boundary,j=source(race);
 // The single-recipient parser needs a clock field, but the host is authoritative
 // about each addressed delivery; requiring none leaves no competing clock law.
 need(j.clock==='none','race.clock must be none; use addressed host clocks');
 need(exact(host,roles)&&exact(addresses,Object.keys(j.operations))&&Object.values(addresses).every(x=>typeof x==='string'&&x.length>0)&&
   new Set(Object.values(addresses)).size===Object.keys(addresses).length,'declare distinct operation addresses and both host roles');
 const size=j.initial[0].x.length, owners=new Map(), clocks={};
 for(const role of roles){
   const r=host[role];
   need(exact(r,['clock','start','reports'])&&r.reports&&typeof r.reports==='object'&&!Array.isArray(r.reports),'bad addressed host declaration');
   clocks[role]=['none','exact'].includes(r.clock)?r.clock:parse(r.clock);
   need(typeof clocks[role]==='string'||cmp(clocks[role],zero)>0,'nonpositive clock resolution');
   for(const xs of [r.start,...Object.values(r.reports)]){
     need(Array.isArray(xs)&&xs.length>0&&new Set(xs.map(actKey)).size===xs.length&&xs.every(a=>allow(j.actions,a)),'undeliverable or duplicate command menu');
     need(role==='provider'||!xs.some(a=>a[0]==='finish'),'only provider can settle the whole boundary');
   }
   for(const l of Object.keys(r.reports)){
     need(Object.hasOwn(j.routes,l)&&!owners.has(l),'report route missing or has multiple recipients');
     owners.set(l,role);
   }
 }
 need(owners.size===Object.keys(j.routes).length,'unaddressed report route');
 return {boundary,j,host,owners,clocks,size,addresses};
}
export function menu(ctx,s){
 return !s.wake?[]:s.report===null?ctx.host[s.wake].start:ctx.host[s.wake].reports[s.report];
}
export function entries(ctx){
 return nativeInitial(ctx.j).map(frame=>({frame,wake:'provider',report:null,view:null,starting:true,timerOwner:null,pendingOwner:null}));
}
function address(ctx,e,a){
 const op=e.op??a?.[1];
 return op===undefined?{}:{address:ctx.addresses[op]};
}
// The emitted labels retain scheduling, duration, and physical authority;
// the report occurrence viewed by the controller is separately addressed.
export function advance(ctx,s,a=null){
 const awake=s.wake!==null;
 if(awake?!allow(menu(ctx,s),a):a!==null)return [{bad:'command outside actual callback authority'}];
 const results=awake?issueNative(ctx.j,s.frame,a):stepNative(ctx.j,s.frame);
 return results.map(e=>{
   const token={at:e.frame?show(e.frame.now):e.cut??show(s.frame.now),kind:e.tag??'refusal',
      ...(awake?{issuer:s.wake,act:a}:{}),...address(ctx,e,a),
      ...(e.effect===undefined?{}:{effect:e.effect}),
      ...(e.label===undefined?{}:{label:e.label}),
      ...(e.tag==='fire'||e.tag==='cancel'?{timerOwner:s.timerOwner}:{}),
      ...(e.tag==='commit'?{pendingOwner:s.pendingOwner}:{})};
   if(e.reason)return {bad:e.reason,token};
   let wake=null,report=null,view=null,starting=false;
   if(s.starting){wake='client';}
   else if(e.view!==undefined){
     report=e.label;wake=ctx.owners.get(report);
     view=observation({...ctx.j,clock:ctx.clocks[wake]},report,e.frame.now);
   }
   let {timerOwner,pendingOwner}=s;
   if(e.tag==='arm')timerOwner=s.wake;
   if(e.tag==='cancel')timerOwner=null;
   if(e.tag==='fire'){pendingOwner=timerOwner;timerOwner=null;}
   if(e.tag==='dispatch')pendingOwner=s.wake;
   if(e.tag==='commit')pendingOwner=null;
   const next={frame:e.frame,wake,report,view,starting,timerOwner,pendingOwner};
   return {next,token,complete:e.complete===true};
 });
}
export function requestOf(ctx,request){
 need(exact(request,['invariant','goal'])&&exact(request.goal,['modes','predicates']),'expected client invariant and final assertion');
 const constraints=xs=>{
   need(Array.isArray(xs),'expected affine halfspaces');
   return xs.map(h=>{
     need(exact(h,['a','b'])&&Array.isArray(h.a)&&h.a.length===ctx.size,'ill-typed client assertion');
     return {a:h.a.map(x=>parse(x)),b:parse(h.b)};
   });
 };
 const {goal}=request;
 need(Array.isArray(goal.modes)&&goal.modes.length>0&&goal.modes.every(q=>Object.hasOwn(ctx.j.modes,q)),'invalid goal modes');
 return {invariant:constraints(request.invariant),accept:constraints(goal.predicates),modes:goal.modes};
}
export function assertion(req,s,final=false){
 return satisfies(req.invariant,s.frame.y)&&(!final||req.modes.includes(s.frame.q)&&satisfies(req.accept,s.frame.y));
}
const eq=(c,b)=>[{coef:c,bound:b,strict:false},{coef:c.map(v=>v==='0'?'0':v.startsWith('-')?v.slice(1):'-'+v),
 bound:b==='0'?'0':b.startsWith('-')?b.slice(1):'-'+b,strict:false}];
function flowSlice(velocity,mode){
 // Analytic slice only: argument d is an elapsed duration, not a controller
 // grant. This is the actual affine graph, with no finite table or fake wake.
 const n=velocity.length, relation=[];
 for(let i=0;i<n;i++){
   const c=Array(2*n+2).fill('0');c[i]='1';c[n]=velocity[i];c[n+1+i]='-1';
   relation.push(...eq(c,'0'));
 }
 const d=Array(2*n+2).fill('0');d[n]='-1';relation.push({coef:d,bound:'0',strict:false});
 return {kind:'rational-feedback',world:{state:n,initial:[[]],steps:[[relation]]},
   target:{report:1,argument:1,addresses:['trajectory/'+mode],allowed:[[[]]]},specification:{safe:[[[]]],goal:[[]]}};
}
function pairOf(sourceData){
 need(exact(sourceData,['format','native','boundary','retained'])&&sourceData.format==='timed-open-source/v1','expected original timed open source');
 const a=readBoundary(sourceData.native),b=readBoundary(sourceData.boundary), kept=sourceData.retained;
 need(Array.isArray(kept)&&kept.length===b.size&&new Set(kept).size===kept.length&&kept.every(i=>Number.isSafeInteger(i)&&i>=0&&i<a.size),'bad coordinate reduct');
 // Roles, deadline and native client port addresses cannot move.
 need(same(a.host.client,b.host.client)&&same(a.addresses,b.addresses)&&cmp(a.j.deadline,b.j.deadline)===0,'causal client or deadline interface changed');
 need(same(Object.keys(a.j.modes).sort(),Object.keys(b.j.modes).sort()),'mode projection unsupported');
 return {a,b,kept};
}
export function trajectoryEvidence(sourceData){
 const {a,b,kept}=pairOf(sourceData);
 return Object.keys(a.j.modes).sort().map(q=>({
   mode:q, proof:proveRationalReduct(flowSlice(a.j.modes[q].v.map(show),q),flowSlice(b.j.modes[q].v.map(show),q),kept)
 }));
}
export function relation(sourceData,evidence){
 const {a,b,kept}=pairOf(sourceData), qs=Object.keys(a.j.modes).sort();
 need(Array.isArray(evidence)&&evidence.length===qs.length,'missing affine reduct evidence');
 for(let i=0;i<qs.length;i++){
   const q=qs[i],e=evidence[i];
   need(e?.mode===q&&checkRationalReduct(flowSlice(a.j.modes[q].v.map(show),q),
     flowSlice(b.j.modes[q].v.map(show),q),kept,e.proof).status==='checked-theory-edge','unproved affine trajectory reduct at '+q);
 }
 const project=s=>({...s,frame:{...s.frame,y:kept.map(i=>s.frame.y[i])}});
 const admitted=new Set(entries(b).map(stable));
 need(entries(a).every(s=>admitted.has(stable(project(s)))),'native initial fibre unrepresented');
 function outcomes(s,act){
   const ns=advance(a,s,act);
   if(ns.some(e=>e.bad))return ns;
   const ps=project(s);
   // The peer environment must not be promised inputs the native scheduler
   // refuses. In this profile both clients use the SAME addressed menus.
   if(s.wake==='client'&&!same(menu(a,s),menu(b,ps)))return [{bad:'input menu mismatch'}];
   const choices=advance(b,ps,act).filter(e=>!e.bad);
   for(const e of ns) {
     if(!choices.some(t=>e.complete===t.complete&&same(e.token,t.token)&&same(project(e.next),t.next)))
       return [{bad:'primitive has no timed boundary mate',token:e.token}];
   }
   return ns;
 }
 return {a,b,project,outcomes};
}
export {digest,stable};
