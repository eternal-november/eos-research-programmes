import {createHash} from 'node:crypto';
import {openAssemblyPlantModel,checkOpenAssembly,installOpenAssembly} from '../open-assembly.mjs';
import {elaborateWorldTables} from '../world-tables.mjs';
import {elaborateSpecification} from '../specification.mjs';

// A provisional presentation of an open alternating boundary, not a sealed
// operation summary. All lower and client primitives remain execution cuts.
const clone=structuredClone, json=JSON.stringify;
const rec=x=>x!==null&&typeof x==='object'&&!Array.isArray(x);
const exact=(x,ks)=>rec(x)&&Object.keys(x).length===ks.length&&ks.every(k=>Object.hasOwn(x,k));
const nat=x=>Number.isSafeInteger(x)&&x>=0;
const need=(b,s)=>{if(!b)throw Error(s);};
const unavailable=s=>Object.assign(Error(s),{unavailable:true});
const limit=(b,s)=>{if(!b)throw unavailable(s);};
const same=(a,b)=>json(a)===json(b);
const canonical=x=>Array.isArray(x)?x.map(canonical):rec(x)?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
const digest=x=>createHash('sha256').update(json(canonical(x))).digest('hex');
const unresolved=(reason,detail={})=>({status:'capability-unresolved',reason,...detail});
const protect=f=>{try{return f();}catch(e){return unresolved(e.message);}};
const cut=(q,phase)=>'@cap/'+q+'/'+json(phase);
const row=(command=null,after=null,final=false)=>({command,after,on:{},final});
const clean=c=>({x:clone(c.x),q:c.q,pcs:c.pcs.map(()=>0),pending:clone(c.pending)});
const stateKey=s=>json(canonical(s));

function shape(b){
 need(exact(b,['kind','assembly','provider','client','phase','menus','responseBound'])&&b.kind==='open-capability-boundary/v1','expected an open capability boundary');
 need(b.assembly?.kind==='open-controller-assembly'&&b.assembly.target.actors.length===2,'two addressed boundary roles required');
 const ids=b.assembly.target.actors.map(a=>a.id);
 need(ids.includes(b.provider)&&ids.includes(b.client)&&b.provider!==b.client,'distinct provider and client roles required');
 need(exact(b.phase,['field','idle','closed'])&&typeof b.phase.field==='string'&&Array.isArray(b.phase.idle)&&Array.isArray(b.phase.closed)&&b.phase.closed.length>0,'explicit service phase and closed subset required');
 const w=b.assembly.worldDescription, domain=w.sorts[w.cells[b.phase.field]];
 need(Array.isArray(domain)&&domain.every(x=>typeof x==='string')&&domain.every(p=>Array.isArray(b.menus[p]))&&
   b.phase.idle.every(x=>domain.includes(x))&&b.phase.closed.every(x=>b.phase.idle.includes(x)),'phase partition or client menus incomplete');
 const ports=b.assembly.target.actors.find(a=>a.id===b.client).ports;
 for(const p of domain)need(b.menus[p].every(op=>Object.hasOwn(ports,op))&&new Set(b.menus[p]).size===b.menus[p].length,'menu grants an unknown or duplicate client port');
 need(nat(b.responseBound)&&b.responseBound>0,'positive per-invocation primitive response bound required');
 const proto=b.assembly.target.protocol;
 for(const q of proto.rows){
   const grants=Object.keys(q.grants);
   need(grants.length<=1&&(!grants.length||q.events.length===0),'profile requires a single announced actor turn or uncontrollable event turn');
 }
 return b;
}
function boundaryOf(s){
 need(exact(s,['kind','native','boundary'])&&s.kind==='open-capability-source/v1','expected native provider source and open boundary');
 return shape(s.boundary);
}
function logic(job,assertion){
 const w=elaborateWorldTables(job.worldDescription);need(w.status==='checked','world interpretation unresolved');
 const r=elaborateSpecification({world:w.world,specification:{procedure:null,invariant:assertion.invariant,accept:assertion.accept,score:0,floors:['0']}});
 need(r.status==='checked','client assertion has undeclared fields or invalid syntax');
 return {invariant:r.input.cutGuard.holds,accept:r.input.doctrine.done};
}
function context(b,job,{native=false}={}){
 shape(b);
 need(job.specification?.completion==='safety','reusable open component source must declare recurrent safety, not an unfulfilled global termination obligation');
 need(same(job.target.protocol,b.assembly.target.protocol),'native and boundary scheduling protocols differ');
 const m=openAssemblyPlantModel(job), ids=m.ids, pi=ids.indexOf(b.provider),ci=ids.indexOf(b.client);
 need(same(ids,b.assembly.target.actors.map(a=>a.id)),'role ordering differs');
 const providerPorts=job.target.actors[pi].ports,clientPorts=job.target.actors[ci].ports;
 need(same(clientPorts,b.assembly.target.actors[ci].ports),'client native ports or addresses differ');
 const fields=Object.keys(b.assembly.worldDescription.cells).sort();
 for(const f of fields){
   const sort=b.assembly.worldDescription.cells[f],orig=job.worldDescription.cells[f];
   need(orig!==undefined&&same(job.worldDescription.sorts[orig],b.assembly.worldDescription.sorts[sort]),'retained boundary sort differs: '+f);
 }
 function phase(c){return c.x[b.phase.field];}
 const idle=c=>b.phase.idle.includes(phase(c)),closed=c=>b.phase.closed.includes(phase(c));
 function announced(c,ds){
   const token=cut(c.q,phase(c));
   limit(ds.length===2&&ds.every(xs=>xs.length>0&&xs.at(-1)===token&&xs.slice(0,-1).every(x=>!x.startsWith('@cap/'))),
     'target does not actually deliver the announced turn/service cut');
 }
 function menu(c){
   if(closed(c))return [];
   const all=m.menu(c);
   return all.filter(e=>e.kind!=='grant'||e.actor!==ci||b.menus[phase(c)].includes(e.op));
 }
 const owner=c=>{
   const qs=job.target.protocol.rows[c.q],grants=Object.keys(qs.grants);
   return grants.length?ids.indexOf(grants[0]):-1;
 };
 const projected=c=>({x:Object.fromEntries(fields.map(k=>[k,c.x[k]])),q:c.q,pcs:[0,0],pending:c.pending.filter(p=>p.actor===ci).map(clone)});
 // Abstract provider-private messages are prohibited in the boundary queue;
 // private immediate cut announcements are irrelevant to client matching.
 if(!native)for(const rs of Object.values(job.target.delivery))for(const r of rs)for(const alt of r.alternatives)
   need(alt.every(msg=>msg.actor===b.client||msg.delay===0),'boundary cannot store provider-private pending messages');
 return {b,job,m,ids,pi,ci,providerPorts,phase,idle,closed,announced,menu,owner,projected};
}
function nativeContext(source){
 const b=boundaryOf(source), c=context(b,source.native,{native:true}), a=context(b,b.assembly);
 function matches(before,move,edge){
   const projected=c.projected(before),target=c.projected(edge.to);
   const choices=a.menu(projected).filter(e=>move.kind==='grant'&&move.actor===c.pi?
      e.kind==='grant'&&e.actor===a.pi:e.kind===move.kind&&e.actor===move.actor&&e.op===move.op&&e.next===move.next);
   for(const choice of choices){
     const rs=a.m.step(projected,choice);
     if(rs.unresolved)throw unavailable(rs.unresolved);
     if(rs.error)continue;
     if(rs.edges.some(e=>same(a.projected(e.to),target)&&same(e.delivered[c.ci],edge.delivered[c.ci])))return true;
   }
   return false;
 }
 const origins=a.m.initial;
 for(const s of c.m.initial)need(origins.some(t=>same(a.projected(t),c.projected(s))&&same(t.initial[c.ci],s.initial[c.ci])),
   'native entry is not admitted by the boundary initial relation');
 return {...c,interfaceContext:a,matches};
}
function successorBudget(c,n,budget,ctx){
 if(ctx.idle(n))return 0;
 if(ctx.idle(c))return ctx.b.responseBound;
 return budget-1;
}
function initial(ctx){
 return ctx.m.initial.map(c=>{
   ctx.announced(c,c.initial);
   return {s:{config:clean(c),budget:ctx.idle(c)?0:ctx.b.responseBound},delivered:c.initial};
 });
}
function safe(ctx,s,extra){
 const c=s.config;
 const closedSafe=!ctx.closed(c)||(ctx.m.accept(c.x)&&(!ctx.interfaceContext||ctx.interfaceContext.m.accept(ctx.projected(c).x))&&c.pending.length===0&&ctx.m.menu(c).filter(e=>e.kind==='event').every(e=>{
   const r=ctx.m.step(c,e);if(r.unresolved)throw unavailable(r.unresolved);return !r.error&&r.edges.length===0;
 }));
 return ctx.m.invariant(c.x)&&(!ctx.interfaceContext||ctx.interfaceContext.m.invariant(ctx.projected(c).x))&&
   (!extra||extra.invariant(c.x))&&(ctx.idle(c)||s.budget>0)&&closedSafe;
}
// Exactly one finite table is used by search and certificate replay to interpret
// an original primitive. Search and checking of closure are separate below.
function transitions(ctx,s,move,{abstract=false}={}){
 const r=ctx.m.step(s.config,move);
 if(r.unresolved)throw unavailable(r.unresolved);
 if(r.error)return abstract&&move.actor!==ctx.ci&&r.error==='native command is disabled'?{edges:[]}:{bad:r.error,edges:[]};
 const edges=[];
 for(const e of r.edges){
   ctx.announced(e.to,e.delivered);
   if(ctx.matches&&!ctx.matches(s.config,move,e))return {bad:'native primitive leaves the open boundary relation',edges:[]};
   const budget=successorBudget(s.config,e.to,s.budget,ctx);
   // The boundary denotes permitted behavior, not a physical outcome law.
   // Its provider is constrained by the proved response bound. Client-owned
   // violations are never filtered, and an empty continuation is a deadlock.
   if(abstract&&move.actor!==ctx.ci&&(!ctx.m.invariant(e.to.x)||!ctx.idle(e.to)&&budget<=0||ctx.closed(e.to)&&!ctx.m.accept(e.to.x)))continue;
   edges.push({s:{config:clean(e.to),budget},delivered:e.delivered});
 }
 return {edges};
}
function programRead(program,pc,ds){
 for(const label of ds){
   need(Object.hasOwn(program.rows[pc].on,label),'executable lacks an actually delivered report branch');
   pc=program.rows[pc].on[label];
 }
 return pc;
}
function programShape(ctx,program,actor){
 const ports=ctx.job.target.actors[actor].ports;
 need(exact(program,['start','rows'])&&Array.isArray(program.rows)&&program.rows.length>0&&program.rows.length<=4096&&nat(program.start)&&program.start<program.rows.length,'invalid executable memory');
 for(const r of program.rows){
   const idx=i=>nat(i)&&i<program.rows.length;
   need(exact(r,['command','after','on','final'])&&typeof r.final==='boolean'&&rec(r.on)&&
    (r.command===null?r.after===null:!r.final&&Object.hasOwn(ports,r.command)&&idx(r.after))&&
    Object.values(r.on).every(i=>idx(i)&&(!r.final||program.rows[i].final)), 'invalid executable port, row, branch or finality');
 }
}
function bounds(options={}){
 const {maxBeliefs=100000,maxStates=100000,maxTransitions=2000000}=options;
 need([maxBeliefs,maxStates,maxTransitions].every(n=>nat(n)&&n>0),'positive resource limits required');
 return {maxBeliefs,maxStates,maxTransitions};
}

// Reif-style knowledge construction for safety/visible reachability. The
// opponent ranges over all menu-respecting inputs, not a selected client.
function knowledge(ctx,actor,extra,{abstract=false,...options}={}){
 const limits=bounds(options),states=[],stateIds=new Map(),beliefs=[],beliefIds=new Map(),roots=[];let work=0;
 const stateId=s=>{const k=stateKey(s);if(!stateIds.has(k)){limit(states.length<limits.maxStates,'native state budget exhausted');stateIds.set(k,states.length);states.push(s);}return stateIds.get(k);};
 function add(ids){
   ids=[...new Set(ids)].sort((a,b)=>a-b);const k=json(ids);
   if(!beliefIds.has(k)){limit(beliefs.length<limits.maxBeliefs,'knowledge-state budget exhausted');beliefIds.set(k,beliefs.length);beliefs.push({ids,actions:[]});}
   return beliefIds.get(k);
 }
 function group(es){
   const map=new Map();for(const e of es){const obs=e.delivered[actor],k=json(obs);if(!map.has(k))map.set(k,{obs,ids:[]});map.get(k).ids.push(stateId(e.s));}
   return [...map.values()].map(g=>({obs:g.obs,to:add(g.ids)}));
 }
 for(const g of group(initial(ctx).map(({s,delivered})=>({s,delivered}))))roots.push(g);
 for(let i=0;i<beliefs.length;i++){
   const b=beliefs[i],ss=b.ids.map(j=>states[j]),first=ss[0],configs=ss.map(s=>s.config);
   const phase=ctx.phase(first.config),owner=ctx.owner(first.config);
   need(configs.every(c=>c.q===first.config.q&&ctx.phase(c)===phase),'declared cut does not determine turn and service mode');
   b.terminal=configs.every(ctx.closed);b.safe=ss.every(s=>safe(ctx,s,extra));
   b.goal=b.terminal&&ss.every(s=>!extra||extra.accept(s.config.x));
   if(!b.safe||b.terminal)continue;
   b.controlled=owner===actor;
   const choices=b.controlled?Object.keys(ctx.job.target.actors[actor].ports):[null];
   for(const command of choices){
     const edges=[];let bad=null;
     for(const s of ss){
       const ms=ctx.menu(s.config).filter(m=>!b.controlled||m.op===command);
       if(ms.length===0){bad='unoffered command or nonterminal deadlock';break;}
       let count=0;
       for(const move of ms){
         limit(++work<=limits.maxTransitions,'knowledge transition budget exhausted');
         const r=transitions(ctx,s,move,{abstract});if(r.bad){bad=r.bad;break;}
         count+=r.edges.length;edges.push(...r.edges);
       }
       if(bad)break;if(!count){bad='no permitted primitive continuation';break;}
     }
     b.actions.push({command,bad,next:bad?[]:group(edges)});
   }
 }
 return {ctx,actor,states,beliefs,roots,work};
}
function solve(k,reach){
 const {beliefs:bs}=k;
 if(reach){
   const win=new Set(),rank=new Map(),policy=new Map();
   for(let i=0;i<bs.length;i++)if(bs[i].safe&&bs[i].goal){win.add(i);rank.set(i,0);}
   for(let round=1;;round++){
     const added=[];
     for(let i=0;i<bs.length;i++)if(!win.has(i)&&bs[i].safe&&!bs[i].terminal){
       const a=bs[i].actions.find(a=>!a.bad&&a.next.length&&a.next.every(e=>win.has(e.to)));
       if(a){added.push(i);policy.set(i,a);rank.set(i,round);}
     }
     if(!added.length)break;for(const i of added)win.add(i);
   }
   return {win,rank,policy};
 }
 let win=new Set(bs.flatMap((b,i)=>b.safe&&(!b.terminal||b.goal)?[i]:[]));
 for(;;){const next=new Set([...win].filter(i=>bs[i].terminal||bs[i].actions.some(a=>!a.bad&&a.next.length&&a.next.every(e=>win.has(e.to)))));
   if(next.size===win.size)break;win=next;}
 const policy=new Map();for(const i of win)if(!bs[i].terminal)policy.set(i,bs[i].actions.find(a=>!a.bad&&a.next.length&&a.next.every(e=>win.has(e.to))));
 return {win,policy,rank:new Map()};
}
function emit(k,solution){
 const {beliefs:bs,roots}=k,active=new Set(),todo=roots.map(r=>r.to);
 for(let j=0;j<todo.length;j++){const i=todo[j];if(active.has(i))continue;active.add(i);for(const e of solution.policy.get(i)?.next??[])todo.push(e.to);}
 const rows=[],loc=new Map();for(const i of active){loc.set(i,rows.length);rows.push(row(null,null,bs[i].terminal));}
 const fresh=()=>{const i=rows.length;rows.push(row());return i;};
 function trie(start,edges){
   for(const {obs,to} of edges){
     need(obs.length>0,'cut report missing');let at=start;
     for(let j=0;j<obs.length;j++){
       const token=obs[j],last=j===obs.length-1;
       if(last){need(!Object.hasOwn(rows[at].on,token)||rows[at].on[token]===loc.get(to),'inconsistent observable branch');rows[at].on[token]=loc.get(to);}
       else {if(!Object.hasOwn(rows[at].on,token))rows[at].on[token]=fresh();at=rows[at].on[token];}
     }
   }
 }
 for(const i of active){
   const a=solution.policy.get(i);if(!a)continue;const at=loc.get(i),command=bs[i].controlled?a.command:null;
   if(command!==null){rows[at].command=command;rows[at].after=fresh();trie(rows[at].after,a.next);}else trie(at,a.next);
 }
 const start=fresh();trie(start,roots);limit(rows.length<=4096,'emitted table exceeds the native runner row limit');return {start,rows};
}

// Produce/replay a closed invariant over native configurations and executable
// rows. This does not run the knowledge construction or select a command.
function certificateGraph(ctx,program,actor,extra,{abstract=false,...options}={}){
 programShape(ctx,program,actor);const limits=bounds(options),nodes=[],index=new Map(),roots=[];let work=0;
 const key=n=>stateKey([n.s,n.pc]);
 function add(s,pc){const n={s,pc},k=key(n);if(!index.has(k)){limit(nodes.length<limits.maxStates,'certificate state budget exhausted');index.set(k,nodes.length);nodes.push({...n,edges:[]});}return index.get(k);}
 for(const r of initial(ctx))roots.push(add(r.s,programRead(program,program.start,r.delivered[actor])));
 for(let i=0;i<nodes.length;i++){
   const n=nodes[i],c=n.s.config,r=program.rows[n.pc];
   if(!safe(ctx,n.s,extra))return {bad:'invariant, response budget or closed pending effects violated',at:i};
   n.terminal=ctx.closed(c);
   if(n.terminal){if(!r.final||extra&&!extra.accept(c.x))return {bad:'closed execution does not satisfy finality or client goal',at:i};continue;}
   if(r.final)return {bad:'provider/client stopped on an open boundary',at:i};
   const owned=ctx.owner(c)===actor;
   if(owned&&r.command===null)return {bad:'controller refuses an admitted turn',at:i};
   const moves=ctx.menu(c).filter(m=>!owned||m.op===r.command);
   if(!moves.length)return {bad:'unoffered command or nonterminal deadlock',at:i};
   for(const move of moves){
     limit(++work<=limits.maxTransitions,'certificate transition budget exhausted');
     const out=transitions(ctx,n.s,move,{abstract});if(out.bad)return {bad:out.bad,at:i};
     const pc=owned?r.after:n.pc;
     for(const e of out.edges)n.edges.push(add(e.s,programRead(program,pc,e.delivered[actor])));
   }
   if(!n.edges.length)return {bad:'empty permitted primitive continuation',at:i};
 }
 return {nodes,roots,work};
}
function reachRanks(g){
 const ranks=g.nodes.map(n=>n.terminal?0:null);
 for(let round=1;;round++){let changed=false;
   for(let i=0;i<g.nodes.length;i++)if(ranks[i]===null&&g.nodes[i].edges.length&&g.nodes[i].edges.every(j=>ranks[j]!==null&&ranks[j]<round)){
     ranks[i]=round;changed=true;
   }
   if(!changed)break;
 }
 return ranks.every(n=>n!==null)?ranks:null;
}
function seal(ctx,program,actor,extra,options){
 const g=certificateGraph(ctx,program,actor,extra,options);if(g.bad)return {status:'capability-refuted',reason:g.bad,at:g.at};
 const ranks=extra?reachRanks(g):null;
 if(extra&&!ranks)return {status:'capability-refuted',reason:'client does not surely finish under the reused boundary'};
 return {status:'capability-certified',certificate:{kind:'open-capability-closure/v1',nodes:g.nodes.map((n,i)=>({s:n.s,pc:n.pc,rank:ranks?ranks[i]:null})),roots:g.roots},states:g.nodes.length};
}
function replay(ctx,program,certificate,actor,extra,options={}){
 programShape(ctx,program,actor);const limits=bounds(options),cc=certificate;
 need(exact(cc,['kind','nodes','roots'])&&cc.kind==='open-capability-closure/v1'&&Array.isArray(cc.nodes)&&cc.nodes.length>0&&cc.nodes.length<=limits.maxStates&&Array.isArray(cc.roots),'malformed or oversized closure witness');
 const map=new Map();for(let i=0;i<cc.nodes.length;i++){
   const n=cc.nodes[i];need(exact(n,['s','pc','rank'])&&exact(n.s,['config','budget'])&&nat(n.pc)&&n.pc<program.rows.length&&nat(n.s.budget)&&(extra?nat(n.rank):n.rank===null),'malformed proof node');
   const k=stateKey([n.s,n.pc]);need(!map.has(k),'duplicated closure node');map.set(k,i);
 }
 const roots=initial(ctx).map(r=>map.get(stateKey([r.s,programRead(program,program.start,r.delivered[actor])])));
 need(roots.every(i=>i!==undefined)&&same(roots,cc.roots),'witness does not cover all admitted entries');
 // Replay only reachable proof nodes. Unreachable additions cannot establish
 // anything; rejecting them below also prevents unrelated material in a seal.
 const seen=new Set(),todo=[...roots];let work=0;
 for(let at=0;at<todo.length;at++){
   const i=todo[at];if(seen.has(i))continue;seen.add(i);
   const n=cc.nodes[i],c=n.s.config,r=program.rows[n.pc];
   need(safe(ctx,n.s,extra),'closure violates invariant, response budget or pending effects');
   if(ctx.closed(c)){need(r.final&&(!extra||extra.accept(c.x)&&n.rank===0),'invalid closed proof state');continue;}
   need(!r.final,'closed code cannot witness open service');const owned=ctx.owner(c)===actor;
   need(!owned||r.command!==null,'open turn is refused');
   const moves=ctx.menu(c).filter(m=>!owned||m.op===r.command);need(moves.length>0,'proof has a nonterminal deadlock');let edges=0;
   for(const move of moves){
     limit(++work<=limits.maxTransitions,'certificate replay budget exhausted');
     const out=transitions(ctx,n.s,move,{abstract:options.abstract});need(!out.bad,out.bad);
     for(const e of out.edges){
       edges++;const pc=programRead(program,owned?r.after:n.pc,e.delivered[actor]);
       const j=map.get(stateKey([e.s,pc]));need(j!==undefined,'proof omits an original primitive outcome');
       need(!extra||cc.nodes[j].rank<n.rank,'client completion rank does not decrease');todo.push(j);
     }
   }
   need(edges>0,'proof relies on an empty boundary continuation');
 }
 need(seen.size===cc.nodes.length,'closure contains unreachable added nodes');
 return {status:'capability-evidence-checked',states:seen.size,primitiveChecks:work};
}

function synthesizeProvider(raw,options={}){
 return protect(()=>{
   const source=clone(raw),ctx=nativeContext(source),k=knowledge(ctx,ctx.pi,null,options),s=solve(k,false);
   if(k.roots.some(r=>!s.win.has(r.to)))return {status:'no-shared-provider',scope:'this exact finite support boundary, announced cuts, response bound and all menu-respecting clients',knowledgeStates:k.beliefs.length};
   const program=emit(k,s),sealed=seal(ctx,program,ctx.pi,null,options);if(sealed.status!=='capability-certified')return sealed;
   const artifact={kind:'reusable-open-provider/v1',source:digest(source),boundary:digest(source.boundary),program,certificate:sealed.certificate};
   const checked=checkProvider(source,artifact,options);need(checked.status==='provider-checked','emitted provider failed independent certificate replay');
   return {status:'provider-synthesized',artifact,checked,knowledgeStates:k.beliefs.length,nativeStates:k.states.length,controllerRows:program.rows.length};
 });
}
function certifyProvider(raw,program,options={}){
 return protect(()=>{
   const source=clone(raw),ctx=nativeContext(source),p=clone(program),r=seal(ctx,p,ctx.pi,null,options);
   if(r.status!=='capability-certified')return r;
   return {status:'provider-certified',artifact:{kind:'reusable-open-provider/v1',source:digest(source),boundary:digest(source.boundary),program:p,certificate:r.certificate}};
 });
}
function checkProvider(raw,artifact,options={}){
 return protect(()=>{
   const source=clone(raw),a=clone(artifact),ctx=nativeContext(source);
   try {
     need(exact(a,['kind','source','boundary','program','certificate'])&&a.kind==='reusable-open-provider/v1','invalid provider artifact');
     need(a.source===digest(source)&&a.boundary===digest(source.boundary),'provider evidence is stale for these original laws or boundary');
     const r=replay(ctx,a.program,a.certificate,ctx.pi,null,options);return {...r,status:'provider-checked'};
   }catch(e){return e.unavailable?unresolved(e.message):{status:'provider-evidence-rejected',reason:e.message};}
 });
}
function clientInput(b,request){
 shape(b);need(exact(request,['invariant','accept']),'one client safety and completion specification required');
 return logic(b.assembly,request);
}
function compileClient(raw,request,options={}){
 return protect(()=>{
   const b=clone(raw),req=clone(request),ctx=context(b,b.assembly),extra=clientInput(b,req),opts={...options,abstract:true};
   const k=knowledge(ctx,ctx.ci,extra,opts),s=solve(k,true);
   if(k.roots.some(r=>!s.win.has(r.to)))return {status:'client-not-realizable-in-boundary',scope:'adversarial open boundary with bounded response, not every possible provider implementation',knowledgeStates:k.beliefs.length};
   const program=emit(k,s),r=seal(ctx,program,ctx.ci,extra,opts);if(r.status!=='capability-certified')return r;
   const artifact={kind:'separate-open-client/v1',boundary:digest(b),request:req,program,certificate:r.certificate};
   const checked=checkClient(b,artifact,options);need(checked.status==='client-checked','emitted client failed certificate replay');
   return {status:'client-compiled',artifact,checked,knowledgeStates:k.beliefs.length,controllerRows:program.rows.length};
 });
}
function checkClient(raw,artifact,options={}){
 return protect(()=>{
   const b=clone(raw),a=clone(artifact),ctx=context(b,b.assembly);
   try {
     need(exact(a,['kind','boundary','request','program','certificate'])&&a.kind==='separate-open-client/v1'&&a.boundary===digest(b),'stale or malformed client artifact');
     const extra=clientInput(b,a.request),r=replay(ctx,a.program,a.certificate,ctx.ci,extra,{...options,abstract:true});return {...r,status:'client-checked'};
   }catch(e){return e.unavailable?unresolved(e.message):{status:'client-evidence-rejected',reason:e.message};}
 });
}
function assembled(source,p,c,options){
 const pc=checkProvider(source,p,options);if(pc.status!=='provider-checked')return pc;
 const cc=checkClient(source.boundary,c,options);if(cc.status!=='client-checked')return cc;
 const job=clone(source.native),b=source.boundary;
 job.specification={invariant:['and',job.specification.invariant,b.assembly.specification.invariant,c.request.invariant],
   accept:['and',job.specification.accept,b.assembly.specification.accept,c.request.accept],completion:'sure'};
 const image={kind:'local-controller-assembly/v1',actors:{[b.provider]:clone(p.program),[b.client]:clone(c.program)}};
 return {status:'capability-assembled',job,image,provider:pc,client:cc};
}
function checkCapabilityAssembly(source,provider,client,options={}){
 return protect(()=>{
   const a=assembled(clone(source),clone(provider),clone(client),options);if(a.status!=='capability-assembled')return a;
   const native=checkOpenAssembly(a.job,a.image,options);
   return native.status==='verified-open-assembly'?{status:'capability-assembly-checked',native,provider:a.provider,client:a.client,image:a.image}:
     {status:'capability-assembly-not-certified',native};
 });
}
function installCapabilityAssembly(source,provider,client,options={}){
 return protect(()=>{
   const a=assembled(clone(source),clone(provider),clone(client),options);if(a.status!=='capability-assembled')return a;
   return installOpenAssembly(a.job,a.image,options);
 });
}
export {synthesizeProvider,certifyProvider,checkProvider,compileClient,checkClient,checkCapabilityAssembly,installCapabilityAssembly,cut};
