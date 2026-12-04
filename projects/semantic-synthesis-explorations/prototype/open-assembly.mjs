import {elaborateWorldTables} from './world-tables.mjs';
import {elaborateSpecification} from './specification.mjs';

// Fixed local transducers, shared authored plant, and an external scheduler.
// This checker does not search for a controller or trust component certificates.
const record=x=>x!==null&&typeof x==='object'&&!Array.isArray(x);
const exact=(x,ks)=>record(x)&&Object.keys(x).length===ks.length&&ks.every(k=>Object.hasOwn(x,k));
const need=(ok,reason)=>{if(!ok)throw Error(reason);};
const text=x=>typeof x==='string'&&x.length>0;
const nat=x=>Number.isSafeInteger(x)&&x>=0;
const json=x=>JSON.stringify(x);
const fail=(reason,more={})=>({status:'open-assembly-rejected',reason,...more});
const budget=reason=>Object.assign(new Error(reason),{budget:true});

function prepare(job,image,resolve,live=false){
 need(exact(job,['kind','worldDescription','initial','target','specification'])&&
   job.kind==='open-controller-assembly','expected an authored open assembly');
 const w=job.worldDescription;
 need(record(w)&&w.semantics==='support'&&record(w.sorts)&&record(w.cells)&&record(w.modules),
   'exact finite support world required');
 need(Object.values(w.sorts).every(v=>Array.isArray(v)&&v.length>0),'finite world sorts required');
 need(Object.values(w.modules).every(m=>record(m)&&Object.values(m).every(p=>
   record(p)&&!Object.hasOwn(p,'provider')&&!Object.hasOwn(p,'openCases'))),
   'opaque and partial primitive interpretations are not accepted by this checker');
 const world=elaborateWorldTables(w);
 if(world.status!=='checked')throw Object.assign(new Error('world has unresolved or invalid laws'),{detail:world});
 const t=job.target;
 need(exact(t,['actors','protocol','delivery'])&&Array.isArray(t.actors)&&t.actors.length>0&&t.actors.length<=64,
   'actor capabilities, scheduling protocol and joint delivery required');
 const ids=t.actors.map(a=>a?.id),ports=new Map(),addresses=new Map();
 need(ids.every(text)&&new Set(ids).size===ids.length,'distinct actor identities required');
 for(const a of t.actors){
   need(exact(a,['id','ports'])&&record(a.ports),'invalid actor ports');
   const ps=new Map(Object.entries(a.ports));
   for(const [op,address] of ps){
     need(Object.hasOwn(world.world.kernels,op)&&text(address),'unknown command or address');
     need(!addresses.has(address)||addresses.get(address)===op,'one native address cannot name different laws');
     addresses.set(address,op);
   }
   ports.set(a.id,ps);
 }
 const proto=t.protocol;
 need(exact(proto,['start','rows'])&&Array.isArray(proto.rows)&&proto.rows.length>0&&proto.rows.length<=4096&&
   nat(proto.start)&&proto.start<proto.rows.length,'invalid scheduler protocol');
 const index=n=>nat(n)&&n<proto.rows.length;
 const protocol=proto.rows.map(p=>{
   need(exact(p,['grants','events'])&&record(p.grants)&&Array.isArray(p.events),'invalid protocol state');
   const grants=new Map(Object.entries(p.grants));
   for(const [id,next] of grants)need(ids.includes(id)&&index(next),'invalid grant');
   const events=new Map();
   for(const e of p.events){
     need(exact(e,['name','op','next'])&&text(e.name)&&!events.has(e.name)&&
       Object.hasOwn(world.world.kernels,e.op)&&index(e.next),'invalid uncontrollable event');
     events.set(e.name,e);
   }
   return {grants,events};
 });
 need(record(t.delivery),'joint report delivery laws required');
 const delivery=new Map();let maxDelay=0,maxSend=0;
 for(const [op,cases] of Object.entries(t.delivery)){
   need(Object.hasOwn(world.world.kernels,op)&&Array.isArray(cases),'invalid delivery command');
   const byRaw=new Map();
   for(const c of cases){
     need(exact(c,['raw','alternatives'])&&typeof c.raw==='string'&&!byRaw.has(c.raw)&&
       Array.isArray(c.alternatives)&&c.alternatives.length>0,'invalid joint delivery row');
     const alternatives=c.alternatives.map(messages=>{
       need(Array.isArray(messages)&&messages.length<=256,'invalid message tuple');
       maxSend=Math.max(maxSend,messages.length);
       return messages.map(m=>{
         need(exact(m,['actor','report','delay'])&&ids.includes(m.actor)&&typeof m.report==='string'&&
           nat(m.delay)&&m.delay<=4096,'invalid recipient, label or delay');
         maxDelay=Math.max(maxDelay,m.delay);
         return {actor:ids.indexOf(m.actor),report:m.report,delay:m.delay};
       });
     });
     byRaw.set(c.raw,alternatives);
   }
   delivery.set(op,byRaw);
 }
 need(exact(image,['kind','actors'])&&image.kind==='local-controller-assembly/v1'&&record(image.actors)&&
   Object.keys(image.actors).length===ids.length&&ids.every(id=>Object.hasOwn(image.actors,id)),
   'exactly one local controller per declared actor required');
 const programs=ids.map(id=>{
   const p=image.actors[id];
   need(exact(p,['start','rows'])&&Array.isArray(p.rows)&&p.rows.length>0&&p.rows.length<=4096&&
     nat(p.start)&&p.start<p.rows.length,'invalid local controller');
   const idx=n=>nat(n)&&n<p.rows.length;
   return {start:p.start,rows:p.rows.map((r,row)=>{
     need(exact(r,['command','after','on','final'])&&record(r.on)&&typeof r.final==='boolean'&&
       (r.command===null||ports.get(id).has(r.command))&&
       (r.command===null?r.after===null:idx(r.after)),'invalid command, capability or issue transition');
     need(!r.final||r.command===null,'final node cannot issue a command');
     const on=new Map(Object.entries(r.on));
     for(const next of on.values())need(idx(next)&&(!r.final||p.rows[next]?.final===true),'invalid local report branch or reactivated final node');
     if(!resolve)return {...r,on};
     // Internal demand interface for typed local holes. The concrete
     // checker never calls a resolver. Hole keys are exclusively local.
     return {final:r.final,get command(){return resolve(id,row,null).command;},
       get after(){return resolve(id,row,null).after;},
       on:{get(label){return resolve(id,row,label);}}};
   })};
 });
 const s=job.specification;
 need(exact(s,['invariant','accept','completion'])&&['sure','safety'].includes(s.completion),
   'declare cut invariant, terminal assertion and sure or safety completion');
 const logic=elaborateSpecification({world:world.world,specification:{procedure:null,
   invariant:s.invariant,accept:s.accept,score:0,floors:['0']}});
 if(logic.status!=='checked')throw Object.assign(new Error('invalid assembly assertion'),{detail:logic});
 const cells=Object.keys(w.cells).sort(),sorts=new Map(Object.entries(w.sorts));
 const state=x=>{
   need(exact(x,cells)&&cells.every(k=>sorts.get(w.cells[k]).includes(x[k])),'initial state outside authored sorts');
   return Object.fromEntries(cells.map(k=>[k,x[k]]));
 };
 const vector=ds=>Array.isArray(ds)&&ds.length===ids.length&&ds.every(xs=>Array.isArray(xs)&&xs.every(x=>typeof x==='string'));
 const deliver=(pcs,ds)=>{
   need(vector(ds),'one ordered delivery list per actor required');
   const next=pcs.slice();
   for(let i=0;i<ids.length;i++)for(const r of ds[i]){
     const q=programs[i].rows[next[i]].on.get(r);
     if(q===undefined)return {error:'local controller lacks an actual report branch',actor:ids[i],report:r};
     next[i]=q;
   }
   return {pcs:next};
 };
 need(Array.isArray(job.initial)&&job.initial.length>0,'nonempty joint initial state/report relation required');
 const initial=live?null:job.initial.map(a=>{
   need(exact(a,['x','delivered'])&&vector(a.delivered),'invalid initial state/report pair');
   const d=deliver(programs.map(p=>p.start),a.delivered);
   if(d.error)throw Object.assign(new Error(d.error),{detail:d});
   return {x:state(a.x),q:proto.start,pcs:d.pcs,pending:[],initial:a.delivered};
 });
 const key=c=>json([cells.map(k=>c.x[k]),c.q,c.pcs,c.pending]);
 const terminal=c=>c.pending.length===0&&programs.every((p,i)=>p.rows[c.pcs[i]].final)&&
   [...protocol[c.q].events.values()].every(e=>world.world.kernels[e.op](c.x)===null);
 const moves=c=>{
   const p=protocol[c.q],ms=[];
   for(const [id,next] of p.grants){
     const actor=ids.indexOf(id),node=programs[actor].rows[c.pcs[actor]];
     if(node.command!==null)ms.push({kind:'grant',name:id,actor,op:node.command,next});
   }
   for(const e of p.events.values())ms.push({kind:'event',name:e.name,actor:null,op:e.op,next:e.next});
   return ms;
 };
 const step=(c,m)=>{
   const native=world.world.kernels[m.op](c.x);
   if(!native?.length)return m.kind==='event'?{edges:[]}:{error:'native command is disabled',operation:m.op};
   const issued=c.pcs.slice();
   if(m.actor!==null)issued[m.actor]=programs[m.actor].rows[issued[m.actor]].after;
   const edges=[];
   for(const out of native){
     // Existing exact support composition returns whole successor + raw label.
     // A missing delivery case is an obligation, never a deleted outcome.
     const choices=delivery.get(m.op)?.get(out.label);
     if(!choices)return {unresolved:'missing target delivery law',operation:m.op,raw:out.label};
     for(const sends of choices){
       const all=[...c.pending.map(x=>({...x,delay:x.delay-1})),...sends];
       const delivered=ids.map(()=>[]),pending=[];
       for(const msg of all){
         if(msg.delay===0)delivered[msg.actor].push(msg.report);
         else pending.push(msg);
       }
       const d=deliver(issued,delivered);
       if(d.error)return d;
       need(pending.length<=maxDelay*maxSend,'message-bound invariant failed');
       const x=Object.fromEntries(cells.map(k=>[k,out.x[k]]));
       edges.push({delivered,to:{x,q:m.next,pcs:d.pcs,pending}});
     }
   }
   return {edges};
 };
 return {job,ids,ports,programs,protocol,initial,key,terminal,moves,step,deliver,vector,pendingBatches:delivery,maxDelay,
   invariant:logic.input.cutGuard.holds,accept:logic.input.doctrine.done,completion:s.completion};
}

function explore(job,image,options,resolve){
 const m=prepare(job,image,resolve);
 return exploreFrom(m,m.initial.map(config=>({config,observed:config.initial})),options);
}
// Exploration roots come only from the authored initializer or the live
// stream's private frontier. The driver cannot supply a replacement root.
function exploreFrom(m,seeds,{maxStates=100000}={}){
 const states=[],byKey=new Map(),roots=[],parents=[];
 need(seeds.length>0,'nonempty exploration origin required');
 need(nat(maxStates)&&maxStates>0,'positive exploration budget required');
 function add(c,parent){
   const k=m.key(c);if(byKey.has(k))return byKey.get(k);
   if(states.length>=maxStates)throw budget('reachable product exceeds implementation budget');
   const id=states.length;byKey.set(k,id);states.push({config:c,edges:[],terminal:false});parents.push(parent);return id;
 }
 for(const {config,observed} of seeds)roots.push({delivered:observed,id:add(config,null)});
 const witness=(id,last)=>{
   const trace=[];let n=id;
   while(parents[n]){const p=parents[n];trace.push(p.edge);n=p.from;}
   trace.reverse();if(last)trace.push(last);
   return {initial:states[n].config,trace};
 };
 for(let id=0;id<states.length;id++){
   const node=states[id],c=node.config;
   if(!m.invariant(c.x))return {result:fail('cut invariant violated',{witness:witness(id)})};
   node.terminal=m.terminal(c);
   if(node.terminal){
     if(!m.accept(c.x))return {result:fail('terminal assertion violated',{witness:witness(id)})};
     continue;
   }
   const moves=m.moves(c);
   if(!moves.length)return {result:fail('nonterminal scheduling or pending-report deadlock',{witness:witness(id)})};
   for(const move of moves){
     const step=m.step(c,move);
     const event={kind:move.kind,name:move.name,operation:move.op};
     if(step.unresolved)return {result:{status:'open-assembly-unresolved',reason:step.unresolved,operation:step.operation,raw:step.raw}};
     if(step.error)return {result:fail(step.error,{...step,witness:witness(id,event)})};
     for(const e of step.edges){
       const label={...event,delivered:e.delivered};
       const to=add(e.to,{from:id,edge:label});
       node.edges.push({...label,to});
     }
   }
   if(!node.edges.length)return {result:fail('nonterminal scheduling or pending-report deadlock',{witness:witness(id)})};
 }
 // All-path eventual quiescence on a finite graph needs acyclicity, not
 // just an exit from every SCC. Fairness is not silently added.
 let maxSteps=null;
 if(m.completion==='sure'){
   const indegree=states.map(()=>0),dist=states.map(()=>0);
   for(const n of states)for(const e of n.edges)indegree[e.to]++;
   const queue=indegree.flatMap((d,i)=>d===0?[i]:[]);let at=0;
   while(at<queue.length){const i=queue[at++];for(const e of states[i].edges){
     dist[e.to]=Math.max(dist[e.to],dist[i]+1);if(--indegree[e.to]===0)queue.push(e.to);
   }}
   if(at!==states.length){
     const remain=new Set(indegree.flatMap((d,i)=>d>0?[i]:[]));
     // A residual vertex can be downstream of a cycle. Find an actual
     // repeated predecessor inside the Kahn remainder, then reverse it.
     const pred=new Map();for(const i of remain)for(const e of states[i].edges)if(remain.has(e.to))pred.set(e.to,{from:i,edge:e});
     let n=remain.values().next().value;const seen=new Map(),walk=[];
     while(!seen.has(n)){seen.set(n,walk.length);const p=pred.get(n);need(p,'missing cyclic predecessor');walk.push({node:n,...p});n=p.from;}
     const cyc=walk.slice(seen.get(n)).reverse();
     return {result:fail('reachable cycle prevents sure completion',{witness:witness(n),cycle:cyc.map(p=>({from:p.from,...p.edge}))})};
   }
   maxSteps=dist.reduce((a,b)=>Math.max(a,b),0);
 }
 return {m,states,roots,result:{status:'verified-open-assembly',states:states.length,
   transitions:states.reduce((n,s)=>n+s.edges.length,0),completion:m.completion,maxSteps,
   guarantee:'original shared laws; local observations; all admitted schedules; atomic command cuts'}};
}
function checkOpenAssembly(job,image,options){
 try{return explore(structuredClone(job),structuredClone(image),options).result;}
 catch(e){return {status:'open-assembly-unresolved',reason:e.message,...(e.detail?{detail:e.detail}:{})};}
}
// A completed cut is recognizable exactly when no two executions with
// the same driver trace disagree on terminality. Search the synchronized
// square of the checked graph, not powersets of runtime proof shadows.
function terminalObservability(states,roots,maxPairs){
 const obligation='terminal-observability';
 const unresolved=(reason,more={})=>({status:'open-assembly-install-unresolved',obligation,reason,...more});
 if(!nat(maxPairs)||maxPairs===0)return unresolved('invalid observation pair budget');
 const seen=new Set(),queue=[],byInitial=new Map(),transcripts=new Map();
 function add(a,b,path){
   const k=a<=b?a+':'+b:b+':'+a;
   if(seen.has(k))return;
   if(queue.length>=maxPairs)throw budget('terminal-observability pair budget exhausted');
   seen.add(k);queue.push({a,b,...path});
 }
 function groups(i){
   if(!transcripts.has(i)){
     const byLabel=new Map();
     for(const {kind,name,delivered,to} of states[i].edges){
       const step={kind,name,delivered},k=json(step);
       if(!byLabel.has(k))byLabel.set(k,{step,to:new Set()});
       byLabel.get(k).to.add(to);
     }
     transcripts.set(i,byLabel);
   }
   return transcripts.get(i);
 }
 try{
   for(const r of roots){
     const k=json(r.delivered);
     if(!byInitial.has(k))byInitial.set(k,{initial:r.delivered,ids:new Set()});
     byInitial.get(k).ids.add(r.id);
   }
   for(const {initial,ids:set} of byInitial.values()){
     const ids=[...set];
     for(let a=0;a<ids.length;a++)for(let b=a;b<ids.length;b++)add(ids[a],ids[b],{initial});
   }
   for(let j=0;j<queue.length;j++){
     const {a,b}=queue[j];
     if(states[a].terminal!==states[b].terminal){
       const trace=[];let n=queue[j];
       while(n.from!==undefined){trace.push(n.step);n=queue[n.from];}
       return unresolved('quiescence is not determined by the driver trace',
         {witness:{initial:n.initial,trace:trace.reverse()}});
     }
     const bs=groups(b);
     for(const [label,left] of groups(a)){
       const right=bs.get(label);
       if(right)for(const i of left.to)for(const k of right.to)add(i,k,{from:j,step:left.step});
     }
   }
 }catch(e){if(!e.budget)throw e;return unresolved(e.message,{maxObservationPairs:maxPairs});}
 return {status:'terminal-observable',pairs:queue.length};
}
function installOpenAssembly(job,image,options){
 let proof,liveImage,permit=null,maxPairs,maxStates;
 try{
   liveImage=structuredClone(image);
   maxPairs=options?.maxObservationPairs??100000;
   maxStates=options?.maxStates??100000;
   proof=explore(structuredClone(job),liveImage,{maxStates});
   if(proof.result.status!=='verified-open-assembly')return proof.result;
   const a=options?.liveRevision;
   if(a!==undefined){
     need(exact(a,['authority','actors'])&&typeof a.authority==='symbol'&&Array.isArray(a.actors)&&
       a.actors.length>0&&new Set(a.actors).size===a.actors.length&&a.actors.every(id=>proof.m.ids.includes(id)),
       'live revision requires a scoped in-process host capability');
     permit={authority:a.authority,actors:new Set(a.actors)};
   }
 }catch(e){return {status:'open-assembly-unresolved',reason:e.message};}
 let {m,states}=proof;
 const roots=proof.roots;
 const observability=terminalObservability(states,roots,maxPairs);
 if(observability.status!=='terminal-observable')return observability;
 let frontier=null,pcs=null,q=m.job.target.protocol.start,busy=null,stopped=null,steps=0;
 let ticket=null,revised=false,initialObservation=null;
 const halt=reason=>{stopped={status:'outside-open-assembly-contract',reason,steps};return current();};
 function cutView(model,graph,points,memory){
   if([...points].every(i=>graph[i].terminal))return {status:'done',steps};
   const p=model.protocol[q];
   return {status:'open',step:steps,offers:[...p.grants].flatMap(([id])=>{
     const actor=model.ids.indexOf(id),row=model.programs[actor].rows[memory[actor]];
     return row.command===null?[]:[{actor:id,address:model.ports.get(id).get(row.command)}];
   }),events:[...p.events.keys()]};
 }
 function current(){
   if(stopped)return {...stopped};
   if(!frontier)return {status:'awaiting-initial-delivery'};
   if(busy)return busy.kind==='grant'?{status:'command',actor:busy.name,address:busy.address,step:steps}:
     {status:'awaiting-event-delivery',event:busy.name,step:steps};
   return cutView(m,states,frontier,pcs);
 }
 function initialize(delivered){
   if(stopped)return current();
   if(frontier)return halt('initial delivery already received');
   if(!m.vector(delivered))return halt('invalid initial delivery');
   frontier=new Set(roots.filter(r=>json(r.delivered)===json(delivered)).map(r=>r.id));
   if(!frontier.size)return halt('initial delivery has no authored interpretation');
   pcs=m.deliver(m.programs.map(p=>p.start),delivered).pcs;
   initialObservation=structuredClone(delivered);
   return current();
 }
 function begin(kind,name){
   if(stopped)return current();
   if(!frontier||busy||current().status==='done')return halt('event at wrong protocol phase');
   const p=m.protocol[q];
   if(kind==='grant'){
     const i=m.ids.indexOf(name),node=i<0?null:m.programs[i].rows[pcs[i]];
     if(!p.grants.has(name)||node?.command==null)return halt('grant outside declared local authority');
     busy={kind,name,address:m.ports.get(name).get(node.command),next:p.grants.get(name)};
     pcs=pcs.slice();pcs[i]=node.after;
   }else if(kind==='event'){
     const e=p.events.get(name);if(!e)return halt('undeclared uncontrollable event');
     busy={kind,name,next:e.next};
   }else return halt('invalid scheduling event');
   ticket=null;
   return current();
 }
 function receive(delivered){
   if(stopped)return current();
   if(!frontier||!busy||!m.vector(delivered))return halt('delivery at wrong protocol phase');
   const next=new Set();
   for(const i of frontier)for(const e of states[i].edges)
     if(e.kind===busy.kind&&e.name===busy.name&&json(e.delivered)===json(delivered))next.add(e.to);
   if(!next.size)return halt('delivery outside original joint law');
   const local=m.deliver(pcs,delivered);if(local.error)return halt(local.error);
   pcs=local.pcs;q=busy.next;frontier=next;busy=null;steps++;
   // Proof shadow is only a reject-on-inconsistency guard. It never picks
   // commands, changes a local branch, or emits a report to a component.
   if([...frontier].some(i=>states[i].config.q!==q||json(states[i].config.pcs)!==json(pcs)))
     return halt('local execution disagrees with checked interpretation');
   return current();
 }
 const refused=(reason,more={})=>({status:'live-revision-refused',reason,...more});
 const unresolved=(reason,more={})=>({status:'live-revision-unresolved',reason,...more});
 const qualification=authority=>{
   if(!permit||authority!==permit.authority)return 'missing live revision authority';
   if(revised)return 'this installation has already committed its one live revision';
   if(!frontier||stopped||busy||current().status!=='open')return 'not at a completed active native cut';
   return null;
 };
 function revisionCut(authority){
   const stop=qualification(authority);if(stop)return refused(stop);
   ticket=Symbol('completed open assembly cut');
   return {status:'live-revision-cut',ticket,steps};
 }
 function revise(authority,cut,proposal){
   let stop=qualification(authority);if(stop)return refused(stop);
   if(ticket===null||cut!==ticket)return refused('stale or foreign revision cut');
   try{
     const p=structuredClone(proposal);
     // Cloning a caller object may invoke getters. No verification or
     // commit may use a ticket invalidated by reentry during that copy.
     stop=qualification(authority);if(stop)return refused(stop);
     if(cut!==ticket)return refused('stale or foreign revision cut');
     if(!exact(p,['actors'])||!record(p.actors)||!Object.keys(p.actors).length)
       return refused('revision must supply only authorized local program and row maps');
     const nextImage=structuredClone(liveImage),migrations=new Map();
     for(const [id,change] of Object.entries(p.actors)){
       if(!permit.actors.has(id))return refused('actor outside revision authority',{actor:id});
       if(!exact(change,['program','migrate'])||!Array.isArray(change.migrate))
         return refused('missing local row map',{actor:id});
       nextImage.actors[id]=change.program;
       migrations.set(id,change.migrate);
     }
     const successor=prepare(m.job,nextImage,undefined,true);
     for(const [id,map] of migrations){
       const i=m.ids.indexOf(id),old=m.programs[i].rows,rows=successor.programs[i].rows;
       if(map.length!==old.length||!Array.from(map).every((j,k)=>
         nat(j)&&j<rows.length&&(!old[k].final||rows[j].final)))
         return refused('row map is not total, typed and finality-preserving',{actor:id});
     }
     const migrate=rows=>rows.map((pc,i)=>migrations.has(m.ids[i])?migrations.get(m.ids[i])[pc]:pc);
     const moved=migrate(pcs);
     const seeds=[...frontier].map(i=>{
       const old=states[i].config;
       // Keep each joint possibility. No fresh program start, queue reset,
       // delivery, post-state from the driver or native effect is added.
       return {config:{x:structuredClone(old.x),q:old.q,pcs:migrate(old.pcs),
         pending:structuredClone(old.pending)},observed:initialObservation};
     });
     const next=exploreFrom(successor,seeds,{maxStates});
     const c=next.result;
     if(c.status==='open-assembly-rejected')
       return refused(c.reason,{obligation:'original-live-continuation',
         counterexample:{prefixSteps:steps,suffix:c.witness.trace,...(c.cycle?{cycle:c.cycle}:{}),
           ...(c.report===undefined?{}:{actor:c.actor,report:c.report})}});
     if(c.status!=='verified-open-assembly')return unresolved(c.reason,{obligation:'original-live-continuation'});
     // The seeds have the same actual driver prefix. Its initial vector
     // serves only as a common equality key, never as another delivery.
     const observed=terminalObservability(next.states,next.roots,maxPairs);
     if(observed.status!=='terminal-observable'){
       if(observed.witness)return refused(observed.reason,{obligation:'terminal-observability',
         counterexample:{prefixSteps:steps,suffix:observed.witness.trace}});
       return unresolved(observed.reason,{obligation:'terminal-observability'});
     }
     const admitted=new Set(next.roots.map(r=>r.id));
     need([...admitted].every(i=>next.states[i].config.q===q&&json(next.states[i].config.pcs)===json(moved)),
       'incoherent migrated live frontier');
     // Preflight was effect-free. Commit code and proof shadow together
     // at the serialized cut, retaining the actual driver phase.
     const receipt={status:'live-revision-installed',check:c,observability:observed,fromStep:steps,
       current:cutView(successor,next.states,admitted,moved)};
     m=successor;states=next.states;frontier=admitted;pcs=moved;liveImage=nextImage;
     revised=true;ticket=null;
     return receipt;
   }catch(e){return unresolved(e.message);}
 }
 return {status:'ready',check:proof.result,observability,current,initialize,begin,receive,
   ...(permit?{revisionCut,revise}:{})};
}
// Analysis views share the authored-law interpreter, not an acceptance
// receipt. Concrete check/install still run without a policy resolver.
function openAssemblyProofModel(job,image){
 return prepare(structuredClone(job),structuredClone(image));
}
function replayOpenAssemblyChoices(job,template,resolve,options){
 return explore(job,template,options,resolve).result;
}
// Project the authored plant and scheduling law before choosing local
// controllers. A neutral interpreter consumes every addressed report
// unchanged and leaves its inert row in place. This view emits no code
// and must not be used in place of the original fixed-image checker.
function openAssemblyPlantModel(job){
 const source=structuredClone(job), actors=Array.isArray(source?.target?.actors)?source.target.actors:[];
 const unit={kind:'local-controller-assembly/v1',actors:Object.fromEntries(actors.map(a=>
   [a?.id,{start:0,rows:[{command:null,after:null,on:{},final:true}]}]))};
 const m=prepare(source,unit,(_id,_row,label)=>label===null?{command:null,after:null}:0);
 return {ids:m.ids,initial:m.initial,key:m.key,invariant:m.invariant,accept:m.accept,
   grants:c=>[...m.protocol[c.q].grants.keys()].map(id=>m.ids.indexOf(id)),
   closed:c=>m.protocol[c.q].grants.size===0&&m.terminal(c),
   menu(c){
     const p=m.protocol[c.q], out=[];
     for(const [id,next] of p.grants)for(const op of m.ports.get(id).keys())
       out.push({kind:'grant',actor:m.ids.indexOf(id),next,op});
     for(const e of p.events.values())out.push({kind:'event',actor:null,next:e.next,op:e.op});
     return out;
   },
   // Discard the neutral program's issue update, not the grant kind:
   // disabled grants and disabled events still have different meaning.
   step:(c,move)=>m.step(c,{...move,actor:null})};
}
export {checkOpenAssembly,installOpenAssembly,openAssemblyProofModel,replayOpenAssemblyChoices,openAssemblyPlantModel};
