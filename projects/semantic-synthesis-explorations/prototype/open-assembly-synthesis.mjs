import {checkOpenAssembly,installOpenAssembly,replayOpenAssemblyChoices} from './open-assembly.mjs';

const rec=x=>x!==null&&typeof x==='object'&&!Array.isArray(x);
const exact=(x,keys)=>rec(x)&&Object.keys(x).length===keys.length&&keys.every(k=>Object.hasOwn(x,k));
const nat=x=>Number.isSafeInteger(x)&&x>=0;
const require=(b,reason)=>{if(!b)throw Error(reason);};
const json=JSON.stringify,clone=structuredClone;
const profile='finite-local-sketch/trace-installable';
const unknown=(reason,more={})=>({status:'open-assembly-synthesis-unresolved',profile,reason,...more});

function sketchSpace(job,sketch,maxSlots){
 require(exact(sketch,['kind','actors'])&&sketch.kind==='open-local-sketch/v1'&&rec(sketch.actors),
   'expected a local controller sketch with typed finite rows');
 const actors=job.target?.actors;
 require(Array.isArray(actors)&&actors.length>0&&actors.length<=64&&actors.every(a=>typeof a.id==='string'&&rec(a.ports)),
   'authored actor capabilities required');
 const ids=actors.map(a=>a.id);
 require(new Set(ids).size===ids.length&&Object.keys(sketch.actors).length===ids.length&&ids.every(id=>Object.hasOwn(sketch.actors,id)),
   'one sketch per distinct authored actor required');
 const alphabet=new Map(ids.map(id=>[id,new Set()]));
 // The report alphabet is a grammar bound, not a delivery law. Even an
 // unreachable declared label receives only the allowed memory choices.
 for(const init of job.initial??[])if(Array.isArray(init.delivered))
   init.delivered.forEach((xs,i)=>{if(ids[i]!==undefined&&Array.isArray(xs))for(const x of xs)alphabet.get(ids[i]).add(x);});
 for(const rows of Object.values(job.target.delivery??{}))for(const row of rows)for(const alt of row.alternatives)for(const m of alt)
   if(alphabet.has(m.actor))alphabet.get(m.actor).add(m.report);
 require([...alphabet.values()].every(xs=>[...xs].every(x=>typeof x==='string')),'invalid declared report alphabet');
 const slots=new Map(),data=new Map();
 const key=(id,row,label)=>json([id,row,label]);
 let variableSlots=0;
 function add(k,domain,descriptor){
   require(slots.size<maxSlots,'local sketch slot budget exhausted');
   require(domain.length>0,'empty local grammar slot');
   const entry={domain,descriptor,k};
   slots.set(k,entry);if(domain.length>1)variableSlots++;
 }
 for(const a of actors){
   const p=sketch.actors[a.id];
   require(exact(p,['start','rows'])&&Array.isArray(p.rows)&&p.rows.length>0&&p.rows.length<=4096&&
     nat(p.start)&&p.start<p.rows.length,'invalid local memory range or start');
   require(p.rows.every(r=>exact(r,['final','issues','reports'])&&typeof r.final==='boolean'&&Array.isArray(r.issues)&&rec(r.reports)),
     'each local row declares finality, allowed issue choices and report constraints');
   const all=p.rows.map((_,i)=>i),finals=all.filter(i=>p.rows[i].final),labels=[...alphabet.get(a.id)].sort();
   const rowIndex=i=>nat(i)&&i<p.rows.length;
   for(let i=0;i<p.rows.length;i++){
     const r=p.rows[i],choices=new Map(),guard=r.final?finals:all;
     require(r.issues.length>0&&r.issues.length<=65536,'invalid finite issue choice list');
     for(const issue of r.issues){
       require(exact(issue,['command','after'])&&(issue.command===null?issue.after===null:
         (!r.final&&typeof issue.command==='string'&&Object.hasOwn(a.ports,issue.command)&&rowIndex(issue.after))),
         'issue choice violates local capability, continuation type or finality');
       choices.set(json(issue),issue);
     }
     add(key(a.id,i,null),[...choices.values()],{actor:a.id,row:i,kind:'issue'});
     for(const l of Object.keys(r.reports))require(alphabet.get(a.id).has(l),'report constraint not addressed to this actor in the authored alphabet');
     for(const l of labels){
       const d=Object.hasOwn(r.reports,l)?r.reports[l]:guard;
       require(Array.isArray(d)&&d.length>0&&d.every(j=>rowIndex(j)&&(!r.final||p.rows[j].final)),
         'report transition outside local range or reactivates final memory');
       add(key(a.id,i,l),Object.hasOwn(r.reports,l)?[...new Set(d)]:guard,{actor:a.id,row:i,kind:'report',label:l});
     }
   }
   data.set(a.id,{labels,p});
 }
 function materialize(assignment){
   const read=(id,i,l)=>{const k=key(id,i,l);return assignment.has(k)?assignment.get(k):slots.get(k).domain[0];};
   return {kind:'local-controller-assembly/v1',actors:Object.fromEntries(ids.map(id=>{
     const {p,labels}=data.get(id);
     return [id,{start:p.start,rows:p.rows.map((r,i)=>({...read(id,i,null),final:r.final,
       on:Object.fromEntries(labels.map(l=>[l,read(id,i,l)]))}))}];
   }))};
 }
 return {slots,key,materialize,variableSlots};
}
class Demand extends Error{
 constructor(slot){super('unassigned private controller choice');this.slot=slot;}
}

function synthesizeOpenAssembly(job,sketch,options={}){
 try{
   const source=clone(job),grammar=clone(sketch),{maxSearchNodes=100000,maxSlots=100000}=options;
   require(nat(maxSearchNodes)&&maxSearchNodes&&nat(maxSlots)&&maxSlots,'positive synthesis budgets required');
   const s=sketchSpace(source,grammar,maxSlots),assignment=new Map(),frames=[],template=s.materialize(assignment);
   const summary={nodes:0,semanticPrunes:0,installAmbiguities:0,unresolvedBranches:0,variableSlots:s.variableSlots};
   let firstUnresolved=null,firstAmbiguity=null,firstRefutation=null;
   const resolve=(id,row,label)=>{
     const k=s.key(id,row,label),slot=s.slots.get(k);
     require(slot,'authored delivery escaped the local report grammar');
     if(slot.domain.length===1)return slot.domain[0];
     if(assignment.has(k))return assignment.get(k);
     throw new Demand(slot);
   };
   function advance(){
     while(frames.length){
       const f=frames.at(-1);
       if(++f.at<f.slot.domain.length){assignment.set(f.slot.k,f.slot.domain[f.at]);return true;}
       frames.pop();assignment.delete(f.slot.k);
     }
     return false;
   }
   function opened(reason,detail){
     summary.unresolvedBranches++;
     if(!firstUnresolved)firstUnresolved={reason,detail};
   }
   do{
     if(summary.nodes===maxSearchNodes)return unknown('search node budget exhausted',{summary});
     summary.nodes++;
     let replay;
     try{replay=replayOpenAssemblyChoices(source,template,resolve,options);}
     catch(e){
       if(e instanceof Demand){
         frames.push({slot:e.slot,at:0});assignment.set(e.slot.k,e.slot.domain[0]);
         continue;
       }
       opened(e.message);
     }
     if(replay?.status==='open-assembly-rejected'){
       // A reached refutation consulted only assigned slots. It applies to
       // every full completion of this branch, not an arbitrary completion.
       summary.semanticPrunes++;
       if(!firstRefutation)firstRefutation=replay;
     }else if(replay?.status==='verified-open-assembly'){
       // No unassigned slot was used anywhere in this original reachable
       // graph. Canonical values in unused rows do not change its executions.
       const image=s.materialize(assignment),checked=checkOpenAssembly(source,image,options);
       if(checked.status!=='verified-open-assembly')
         return unknown('concrete checker disagreed with synthesis replay',{checked,summary});
       const installed=installOpenAssembly(source,image,options);
       if(installed.status==='ready')return {status:'open-assembly-synthesized',profile,image,checked,
         installation:installed.observability,summary};
       if(installed.status==='open-assembly-install-unresolved'&&installed.obligation==='terminal-observability'&&installed.witness){
         summary.installAmbiguities++;if(!firstAmbiguity)firstAmbiguity=installed;
       }else opened(installed.reason,installed);
     }else if(replay)opened(replay.reason,replay);
     // Continue at next completion of a genuine local decision; choosing
     // after the delivered trace would otherwise amount to hidden-state access.
     if(!advance())break;
   }while(true);
   if(firstUnresolved)return unknown('one or more grammar branches remain unchecked',{summary,firstUnresolved});
   return {status:'no-installable-policy-in-local-sketch',profile,summary,firstRefutation,firstAmbiguity,
     scope:'this exact finite sketch grammar, authored support laws and target trace; no claim for larger memories or changed information'};
 }catch(e){return unknown(e.message);}
}
// A concrete candidate must obey the grammar independently of search.
function checkOpenAssemblySketchMembership(job,sketch,image,{maxSlots=100000}={}){
 try{
   const s=sketchSpace(clone(job),clone(sketch),maxSlots), candidate=clone(image);
   const template=s.materialize(new Map()),ids=Object.keys(template.actors);
   const wrong=reason=>({status:'open-assembly-image-outside-sketch',reason});
   if(!exact(candidate,['kind','actors'])||candidate.kind!==template.kind||!exact(candidate.actors,ids))
     return wrong('actor set or image shape differs');
   for(const id of ids){
     const p=candidate.actors[id],t=template.actors[id];
     if(!exact(p,['start','rows'])||p.start!==t.start||!Array.isArray(p.rows)||p.rows.length!==t.rows.length||
       !Array.from(p.rows).every((r,i)=>exact(r,['command','after','on','final'])&&
         r.final===t.rows[i].final&&exact(r.on,Object.keys(t.rows[i].on))))
       return wrong('start, private rows, finality or report alphabet differs');
   }
   for(const {domain,descriptor:{actor,row,kind,label}} of s.slots.values()){
     const r=candidate.actors[actor].rows[row];
     if(kind==='issue'?!domain.some(v=>v.command===r.command&&v.after===r.after):!domain.includes(r.on[label]))
       return wrong('command or addressed memory choice outside grammar');
   }
   return {status:'open-assembly-image-in-sketch'};
 }catch(e){return {status:'open-assembly-sketch-membership-unresolved',reason:e.message};}
}
export {synthesizeOpenAssembly,checkOpenAssemblySketchMembership};
