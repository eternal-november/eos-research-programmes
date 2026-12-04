import {parse,satisfies,zero} from '../interruptible-hybrid/source.mjs';
import {solveKnowledge} from '../interruptible-hybrid/knowledge-game.mjs';
import {checkOriginalTimedAssembly} from '../timed-open-capabilities/capability.mjs';
import {KIND,PROGRAM,readSource,checkDerivedBoundary,cap,meter,digest,stable,need,same} from './residual.mjs';

const CLIENT='derived-timed-client/v1';
const own=(x,k)=>Object.hasOwn(x,k);
const nat=n=>Number.isSafeInteger(n)&&n>=0;
const ids=xs=>[...new Set(xs)].sort((a,b)=>a-b);
function readGraph(B,req,tick){
 need(B?.format===KIND&&Array.isArray(B.nodes)&&B.nodes.length&&Array.isArray(B.roots)&&B.roots.length&&
      nat(B.dimension)&&B.dimension>0&&Array.isArray(B.modes)&&B.modes.length,'invalid derived timed graph');
 const index=i=>nat(i)&&i<B.nodes.length;
 need(B.roots.every(index),'invalid derived entries');
 const vec=x=>{need(Array.isArray(x)&&x.length===B.dimension,'invalid retained trajectory point');return x.map(v=>parse(v));};
 const hs=h=>{need(Array.isArray(h),'expected affine assertions');return h.map(o=>({a:vec(o.a),b:parse(o.b)}));};
 need(req?.goal&&Array.isArray(req.goal.modes)&&req.goal.modes.length>0&&req.goal.modes.every(q=>B.modes.includes(q)),'invalid requested goal modes');
 const guard=hs(req.invariant),post=hs(req.goal.predicates);
 function cut(c){
   need(c&&B.modes.includes(c.mode)&&typeof c.clientWake==='boolean'&&Array.isArray(c.menu)&&
     (c.clientWake?typeof c.observation==='string':c.observation===null),'ill-typed timed cut');
   return {...c,x:vec(c.x)};
 }
 const indegree=Array(B.nodes.length).fill(0);
 const nodes=B.nodes.map(n=>{
   tick();need(Array.isArray(n.arcs)&&n.arcs.length>0,'omitted primitive successors');
   const c=cut(n.color);
   const arcs=n.arcs.map(a=>{
     tick();
     need(c.clientWake?c.menu.some(x=>same(x,a.input)):a.input===null,'invented transition authority');
     if(a.bad)return a;
     const pre=vec(a.pre);
     if(own(a,'to')){need(index(a.to),'unknown successor');indegree[a.to]++;return {...a,pre};}
     return {...a,pre,settled:cut(a.settled)};
   });
   for(const m of c.menu)need(arcs.some(a=>same(a.input,m)),'omitted possible authorized input');
   return {c,arcs};
 });
 const pending=indegree.flatMap((d,i)=>d===0?[i]:[]);
 for(let i=0;i<pending.length;i++)for(const a of nodes[pending[i]].arcs)if(!a.bad&&own(a,'to')&&--indegree[a.to]===0)pending.push(a.to);
 need(pending.length===nodes.length,'cyclic or unsupported bounded-time graph');
 const safe=c=>satisfies(guard,c.x);
 const actions=[...new Map(nodes.flatMap(n=>n.c.menu).map(a=>[stable(a),a])).values()];
 const before=a=>!a.bad&&satisfies(guard,a.pre);
 const final=a=>a.settled&&safe(a.settled)&&req.goal.modes.includes(a.settled.mode)&&satisfies(post,a.settled.x);
 function close(todo,arcs=[]){
   const next=new Map(),seen=new Set();let bad=false,good=false;
   while(todo.length||arcs.length){
     tick();
     if(arcs.length){
       const a=arcs.pop();
       // An affine halfspace holds throughout a constant-velocity segment iff
       // it holds at both ends. Check pre-reset as well as post-reset.
       if(!before(a)){bad=true;continue;}
       if(a.settled){if(final(a))good=true;else bad=true;continue;}
       todo.push(a.to);continue;
     }
     const id=todo.pop(),{c,arcs:following}=nodes[id];
     if(seen.has(id))continue;seen.add(id);
     if(!safe(c)){bad=true;continue;}
     if(c.clientWake){
       if(!next.has(c.observation))next.set(c.observation,[]);
       next.get(c.observation).push(id);
     }else arcs.push(...following);
   }
   return {next,good,bad};
 }
 const root=close(B.roots.slice());
 const initial=!root.bad&&root.next.size===1&&root.next.has('start')?ids(root.next.get('start')):null;
 const prefix=(id,act)=>{
   const n=nodes[id],arcs=n.arcs.filter(a=>same(a.input,act));
   return !arcs.length||!safe(n.c)?{bad:true,good:false,next:new Map()}:close([],arcs);
 };
 return {initial,prefix,actions};
}
// Optional normative result, kept separate from the derived physical interface.
// On a finite horizon DAG all continuations stay strictly closer to the
// deadline sink in remaining native steps (not in measured physical seconds).
export function derivePermissiveDiscipline(boundary,baseRequest,options){
 return cap(()=>{
   const tick=meter(options),g=readGraph(boundary,baseRequest,tick);
   if(!g.initial)return {status:'no-admissible-initial-client'};
   const positions=[], known=new Map();
   const name=h=>{
      const set=ids(h),s=stable(set);
      if(!known.has(s)){known.set(s,positions.length);positions.push({set,actions:[]});}
      return known.get(s);
   };
   const root=name(g.initial);
   for(let i=0;i<positions.length;i++){
      const {set,actions}=positions[i];tick();
      for(const act of g.actions){
        tick();const group=new Map();let bad=false,success=false;
        for(const s of set){
          const p=g.prefix(s,act);bad||=p.bad;success||=p.good;
          for(const [obs,xs] of p.next) {
            if(!group.has(obs))group.set(obs,[]);
            for(const n of xs)group.get(obs).push(n);
          }
        }
        if(!bad&&(success||group.size))actions.push({act,on:Object.fromEntries([...group].map(([obs,xs])=>[obs,name(xs)]))});
      }
   }
   // Rank by a topological order of the belief DAG. Not a smallest-attractor
   // rank: accepting only its rank-decreasing actions needlessly removes
   // successful alternatives that use more of the authored horizon.
   const degree=Array(positions.length).fill(0);
   for(const p of positions)for(const a of p.actions)for(const n of Object.values(a.on))degree[n]++;
   const order=degree.flatMap((d,i)=>d===0?[i]:[]);
   for(let i=0;i<order.length;i++)for(const a of positions[order[i]].actions)
      for(const n of Object.values(a.on))if(--degree[n]===0)order.push(n);
   need(order.length===positions.length,'observation game contradicts bounded-horizon progress');
   const all=Array(positions.length);
   for(const i of order.reverse()){
      tick();all[i]=positions[i].actions.filter(a=>Object.values(a.on).every(n=>all[n].length>0));
   }
   if(!all[root].length)return {status:'no-admissible-initial-client',beliefs:positions.length};
   const keep=[root],seen=new Map([[root,0]]);
   for(let i=0;i<keep.length;i++)for(const a of all[keep[i]])for(const n of Object.values(a.on))
      if(!seen.has(n)){seen.set(n,keep.length);keep.push(n);}
   return {status:'permissive-client-discipline',scope:'fixed-lower-native-boundary-and-base-request',
      boundary:digest(boundary),request:digest(baseRequest),initial:0,rows:keep.map(n=>all[n].map(a=>({
        act:a.act,on:Object.fromEntries(Object.entries(a.on).map(([obs,m])=>[obs,seen.get(m)]))
      })))};
 });
}
function checkProgram(g,p,tick){
 need(p?.format===PROGRAM&&p.role==='client'&&Array.isArray(p.rows)&&p.rows.length>0,'invalid emitted client image');
 const valid=i=>nat(i)&&i<p.rows.length;
 need(valid(p.initial)&&p.rows.every(r=>g.actions.some(a=>same(a,r.act))&&r.on&&typeof r.on==='object'&&!Array.isArray(r.on)&&
      Object.values(r.on).every(valid)),'invalid client image instruction or branch');
 need(g.initial!==null,'no assured client start');
 const todo=g.initial.map(id=>[id,p.initial]),found=new Set(),closure=[];
 while(todo.length){
   tick();const [id,pc]=todo.pop(),k=stable([id,pc]);
   if(found.has(k))continue;found.add(k);
   const r=p.rows[pc],q=g.prefix(id,r.act);
   need(!q.bad&&(q.good||q.next.size),'emitted instruction has a bad or empty actual prefix');
   const next=[];
   for(const [obs,xs] of q.next){
      need(own(r.on,obs),'missing actual upper report branch');
      for(const n of ids(xs))next.push([n,r.on[obs]]);
   }
   closure.push([id,pc,q.good,next]);todo.push(...next);
 }
 return {status:'checked-derived-client-code',prefixes:found.size,closure:digest(closure.map(stable).sort())};
}
export function compileDerivedClient(boundary,request,options){
 return cap(()=>{
   const tick=meter(options),g=readGraph(boundary,request,tick);
   const result=g.initial?solveKnowledge(g.initial,g.actions,g.prefix,tick):null;
   if(!result?.won)return {status:'no-client-in-derived-boundary',boundary:digest(boundary),nativeNonexistence:false,
       scope:'fixed-lower-program-and-exact-derived-interface-only'};
   const program={format:PROGRAM,role:'client',initial:0,rows:result.rows};
   const checked=checkProgram(g,program,tick);
   return {status:'derived-client-compiled',artifact:{format:CLIENT,boundary:digest(boundary),request,program,closure:checked.closure},
      knowledge:result.count};
 });
}
export function checkDerivedClient(boundary,client,options){
 return cap(()=>{
   need(client?.format===CLIENT&&client.boundary===digest(boundary),'stale derived-client boundary');
   const tick=meter(options),g=readGraph(boundary,client.request,tick),r=checkProgram(g,client.program,tick);
   need(r.closure===client.closure,'client receipt mismatch');
   return r;
 },'derived-client-evidence-rejected');
}
export function recheckOriginalAssembly(source,client,options){
 return cap(()=>{
   const {kept,ctx,lower}=readSource(source);
   const lift=h=>{const a=Array(ctx.size).fill('0');kept.forEach((k,i)=>{a[k]=h.a[i];});return {a,b:h.b};};
   const request={invariant:client.request.invariant.map(lift),goal:{modes:client.request.goal.modes,predicates:client.request.goal.predicates.map(lift)}};
   // Mechanical identity adapter for the ORIGINAL checker only. The upper
   // solver never receives this native presentation as a boundary.
   const job={native:source.native,boundary:source.native,retained:Array.from({length:ctx.size},(_,i)=>i)};
   return checkOriginalTimedAssembly(job,lower,client.program,request,options);
 });
}
export function checkDerivedAssembly(source,boundaryArtifact,client,options){
 const comparison=checkDerivedBoundary(source,boundaryArtifact,options);
 if(comparison.status!=='checked-timed-residual')return comparison;
 const upper=checkDerivedClient(boundaryArtifact.boundary,client,options);
 if(upper.status!=='checked-derived-client-code')return upper;
 const native=recheckOriginalAssembly(source,client,options);
 return native.status==='timed-execution-checked'?{status:'checked-derived-assembly',comparison,upper,native}:native;
}
