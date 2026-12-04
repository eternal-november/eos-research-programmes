import {counted,Budget,Unsupported,zero,show} from '../interruptible-hybrid/source.mjs';
import {solveKnowledge} from '../interruptible-hybrid/knowledge-game.mjs';
import {roles,need,exact,same,stable,digest,readBoundary,menu,entries,advance,requestOf,assertion,trajectoryEvidence,relation} from './race.mjs';

const own=(o,k)=>Object.hasOwn(o,k);
const PROGRAM='addressed-timed-handler/v1';
const protect=(run,rejected='timed-capability-unresolved')=>{
 try{return run();}catch(e){
   if(e instanceof Budget||e instanceof Unsupported)return {status:'timed-capability-unresolved',reason:e.message};
   return {status:rejected,reason:e.message};
 }
};
const tickFor=o=>counted(o?.budget??1_000_000).tick;
function withRequest(ctx,req,indices){
 const lift=h=>{
   const a=Array(ctx.size).fill(zero);
   indices.forEach((k,i)=>a[k]=h.a[i]);
   return {a,b:h.b};
 };
 return {...ctx,j:{...ctx.j,invariant:[...ctx.j.invariant,...req.invariant.map(lift)]},
   extra:{invariant:req.invariant.map(lift),accept:req.accept.map(lift),modes:req.modes}};
}
function checkedMove(ctx,s,a){
 if(ctx.extra&&!assertion(ctx.extra,s))return [{bad:'client invariant at native cut'}];
 return advance(ctx,s,a).map(e=>e.complete&&ctx.extra&&!assertion(ctx.extra,e.next,true)?
    {...e,bad:'client final assertion at physical deadline'}:e);
}
function allActions(ctx,role){
 const h=ctx.host[role],m=new Map();
 for(const a of [...h.start,...Object.values(h.reports).flat()])m.set(stable(a),a);
 return [...m.values()];
}
function enabled(ctx,s){
 return s.wake?menu(ctx,s):[null];
}
function synthesize(ctx,role,step,tick){
 // This is the existing finite observation-subset solver. Only actual
 // addressed wakes end a controller's hidden prefix; time does not wake it.
 function close(todo){
   const next=new Map(),seen=new Set();let good=false,bad=false;
   while(todo.length){
     tick();const e=todo.pop();
     if(e.bad){bad=true;continue;}
     if(e.complete){good=true;continue;}
     const s=e.next,k=stable(s);
     if(seen.has(k))continue;seen.add(k);
     if(s.wake===role){
       const v=s.view??'start';
       if(!next.has(v))next.set(v,[]);
       next.get(v).push(s);
     }else for(const a of enabled(ctx,s))todo.push(...step(s,a));
   }
   return {next,good,bad};
 }
 const root=close(entries(ctx).map(next=>({next})));
 if(root.bad||!root.next.has('start'))return {won:false,count:0};
 const initial=root.next.get('start');
 need(root.next.size===1,'unexpected observation before start');
 const game=solveKnowledge(initial,allActions(ctx,role),(s,a)=>close(step(s,a).slice()),tick);
 return game.won?{...game,program:{format:PROGRAM,role,initial:0,rows:game.rows}}:game;
}
function validate(ctx,role,p){
 const idx=i=>Number.isSafeInteger(i)&&i>=0&&i<p.rows.length;
 need(exact(p,['format','role','initial','rows'])&&p.format===PROGRAM&&p.role===role&&
   Array.isArray(p.rows)&&p.rows.length>0&&idx(p.initial),'invalid handler program');
 const actions=allActions(ctx,role);
 for(const r of p.rows)need(exact(r,['act','on'])&&actions.some(a=>same(a,r.act))&&r.on&&
   typeof r.on==='object'&&!Array.isArray(r.on)&&Object.values(r.on).every(idx),'invalid handler instruction');
}
function PCs(programs){
 return Object.fromEntries(roles.filter(r=>programs[r]).map(r=>[r,programs[r].initial]));
}
function nextPCs(programs,pc,s){
 const r=s.wake,p=programs[r];
 if(!p||s.view===null)return pc;
 const row=p.rows[pc[r]];
 if(!own(row.on,s.view))return null;
 return {...pc,[r]:row.on[s.view]};
}
function actions(ctx,programs,pc,s){
 return s.wake&&programs[s.wake]?[programs[s.wake].rows[pc[s.wake]].act]:enabled(ctx,s);
}
function unfold(ctx,programs,step,tick){
 for(const r of roles)if(programs[r])validate(ctx,r,programs[r]);
 const pc=PCs(programs),seen=new Map(),terminals=new Set();
 const todo=entries(ctx).map(s=>({pc,s,trail:null}));
 const trace=(trail,token)=>{
   const arr=[token];for(let p=trail;p;p=p.prev)arr.push(p.token);
   return arr.reverse().filter(Boolean);
 };
 while(todo.length){
   tick();const {pc,s,trail}=todo.pop(),id=stable([s,pc]);
   if(seen.has(id))continue;
   const arcs=[];
   for(const a of actions(ctx,programs,pc,s)){
     const es=step(s,a);need(es.length>0,'primitive deadlock');
     for(const e of es){
       tick();
       if(e.bad)return {status:'timed-native-rejected',reason:e.bad,trace:trace(trail,e.token)};
       if(e.complete){
         const final=stable([e.next,e.token,pc]);
         terminals.add(final);arcs.push(['terminal',e.token,final]);continue;
       }
       const np=nextPCs(programs,pc,e.next);
       if(!np)return {status:'timed-native-rejected',reason:'missing actual addressed report branch',trace:trace(trail,e.token)};
       arcs.push(['step',e.token,stable([e.next,np])]);
       todo.push({pc:np,s:e.next,trail:{prev:trail,token:e.token}});
     }
   }
   seen.set(id,digest(arcs.map(stable).sort()));
 }
 need(terminals.size>0,'no successful native deadline');
 const closure=[...seen.entries()].map(([k,v])=>[digest(k),v]).sort((a,b)=>a[0].localeCompare(b[0]));
 return {status:'timed-execution-checked',prefixes:seen.size,terminals:terminals.size,
   closure:digest([closure,[...terminals].sort()])};
}
function positive(c){return c.status==='timed-execution-checked';}
function bindProvider(sourceData,program,evidence,options){
 const ctx=relation(sourceData,evidence);
 const check=unfold(ctx.a,{provider:program},ctx.outcomes,tickFor(options));
 if(!positive(check))return check;
 return {status:'timed-provider-certified',artifact:{format:'timed-provider/v1',source:digest(sourceData),
   boundary:digest(sourceData.boundary),program,evidence,closure:check.closure},check};
}
export function certifyTimedProvider(sourceData,program,evidence=undefined,options){
 return protect(()=>bindProvider(sourceData,program,evidence??trajectoryEvidence(sourceData),options),'timed-provider-evidence-rejected');
}
export function synthesizeTimedProvider(sourceData,options){
 return protect(()=>{
   const evidence=trajectoryEvidence(sourceData),ctx=relation(sourceData,evidence);
   const got=synthesize(ctx.a,'provider',ctx.outcomes,tickFor(options));
   if(!got.won)return {status:'no-uniform-provider-for-timed-boundary',knowledge:got.count,
      scope:'exact-presented-native-laws-and-this-boundary',nativeNonexistence:false};
   const made=bindProvider(sourceData,got.program,evidence,options);
   return made.status==='timed-provider-certified'?{...made,status:'timed-provider-synthesized',knowledge:got.count}:made;
 });
}
export function checkTimedProvider(sourceData,artifact,options){
 return protect(()=>{
   need(exact(artifact,['format','source','boundary','program','evidence','closure'])&&artifact.format==='timed-provider/v1'&&
      artifact.source===digest(sourceData)&&artifact.boundary===digest(sourceData.boundary),'stale provider source/interface');
   const result=bindProvider(sourceData,artifact.program,artifact.evidence,options);
   if(result.status!=='timed-provider-certified')return result;
   need(result.artifact.closure===artifact.closure,'provider closure receipt differs');
   return {status:'timed-provider-checked',...Object.fromEntries(Object.entries(result.check).filter(([k])=>k!=='status'))};
 },'timed-provider-evidence-rejected');
}
function clientContext(boundary,request){
 const b=readBoundary(boundary);
 return withRequest(b,requestOf(b,request),Array.from({length:b.size},(_,i)=>i));
}
export function compileTimedClient(boundary,request,options){
 return protect(()=>{
   const ctx=clientContext(boundary,request);
   const step=(s,a)=>checkedMove(ctx,s,a);
   const got=synthesize(ctx,'client',step,tickFor(options));
   if(!got.won)return {status:'client-not-certified-against-timed-boundary',knowledge:got.count,nativeNonexistence:false};
   const c=unfold(ctx,{client:got.program},step,tickFor(options));
   if(!positive(c))return c;
   return {status:'timed-client-compiled',knowledge:got.count,artifact:{format:'timed-client/v1',
      boundary:digest(boundary),request,program:got.program,closure:c.closure}};
 });
}
export function checkTimedClient(boundary,artifact,options){
 return protect(()=>{
   need(exact(artifact,['format','boundary','request','program','closure'])&&artifact.format==='timed-client/v1'&&
      artifact.boundary===digest(boundary),'stale timed client interface');
   const ctx=clientContext(boundary,artifact.request);
   const c=unfold(ctx,{client:artifact.program},(s,a)=>checkedMove(ctx,s,a),tickFor(options));
   if(!positive(c))return c;
   need(artifact.closure===c.closure,'client closure receipt differs');
   return {status:'timed-client-checked',prefixes:c.prefixes,terminals:c.terminals,closure:c.closure};
 },'timed-client-evidence-rejected');
}
function original(sourceData,request){
 const native=readBoundary(sourceData.native),bound=readBoundary(sourceData.boundary),kept=sourceData.retained;
 need(Array.isArray(kept)&&kept.length===bound.size&&new Set(kept).size===kept.length&&kept.every(i=>Number.isSafeInteger(i)&&i>=0&&i<native.size),'bad native assertion pullback');
 return withRequest(native,requestOf(bound,request),kept);
}
// Deliberately does not use the reduced stepping relation or synthesize.
export function checkOriginalTimedAssembly(sourceData,provider,client,request,options){
 return protect(()=>{
   const n=original(sourceData,request);
   return unfold(n,{provider,client},(s,a)=>checkedMove(n,s,a),tickFor(options));
 },'timed-native-rejected');
}
export function checkTimedAssembly(sourceData,provider,client,options){
 const p=checkTimedProvider(sourceData,provider,options);
 if(p.status!=='timed-provider-checked')return p;
 const c=checkTimedClient(sourceData.boundary,client,options);
 if(c.status!=='timed-client-checked')return c;
 const n=checkOriginalTimedAssembly(sourceData,provider.program,client.program,client.request,options);
 return positive(n)?{status:'timed-open-assembly-checked',provider:p,client:c,native:n}:n;
}
export function runTimedAssembly(sourceData,provider,client,options={}){
 const checked=checkTimedAssembly(sourceData,provider,client,options);
 if(checked.status!=='timed-open-assembly-checked')return {status:'refused-before-dispatch',checked};
 return protect(()=>{
   const ctx=original(sourceData,client.request),schedule=options.schedule??[];
   need(Array.isArray(schedule)&&schedule.every(i=>Number.isSafeInteger(i)&&i>=0),'unadmitted driver choices');
   let j=0,pc=PCs({provider:provider.program,client:client.program});
   const take=xs=>xs.length===1?xs[0]:xs[schedule[j++]??0];
   const programs={provider:provider.program,client:client.program};
   const tick=tickFor(options),trace=[];let s=take(entries(ctx));
   while(s){
     tick();
     const a=actions(ctx,programs,pc,s)[0], e=take(checkedMove(ctx,s,a));
     if(!e)return {status:'unadmitted-driver-choice',trace};
     trace.push(e.token);
     if(e.bad)return {status:'unexpected-native-refusal',reason:e.bad,trace};
     if(e.complete)return {status:'timed-native-completed',trace,time:show(e.next.frame.now),
        final:e.next.frame.y.map(show),mode:e.next.frame.q};
     s=e.next;pc=nextPCs(programs,pc,s);
     need(pc,'verified program has no actual branch');
   }
   return {status:'unadmitted-driver-choice',trace};
 });
}
