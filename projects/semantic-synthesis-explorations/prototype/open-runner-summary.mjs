import {createHash} from "node:crypto";
import {checkOpenAssembly,installOpenAssembly} from "./open-assembly.mjs";
import {synthesizeOpenAssembly,checkOpenAssemblySketchMembership} from "./open-assembly-synthesis.mjs";

const rec=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
const exact=(x,ks)=>rec(x)&&Object.keys(x).length===ks.length&&ks.every(k=>Object.hasOwn(x,k));
const nat=x=>Number.isSafeInteger(x)&&x>=0;
const need=(b,reason)=>{if(!b)throw Error(reason);};
const clone=structuredClone,json=JSON.stringify;
const hash=x=>createHash("sha256").update(json(x)).digest("hex");
const summaryKind="open-cut-runner-summary/v1",artifactKind="open-runner-assembly-image/v1";
const unresolved=(reason,more={})=>({status:"open-runner-unresolved",reason,...more});
const protect=f=>{try{return f();}catch(e){return unresolved(e.message);}};

// Source scope for the reusable witness. A peer may change its program,
// the protocol may allow different interleavings, and initial states or
// missions may change. Nothing here detaches a command from its source law.
function boundary(job,runner,maxWork){
 need(nat(maxWork)&&maxWork>0,"positive open-summary work budget required");
 need(job?.kind==="open-controller-assembly"&&job.worldDescription?.semantics==="support"&&
   Array.isArray(job.target?.actors)&&recordDelivery(job.target.delivery)&&Array.isArray(job.initial),
   "expected authored exact open assembly");
 need(exact(runner,["actor","program"])&&typeof runner.actor==="string","expected fixed lower runner with a native actor identity");
 const index=job.target.actors.findIndex(a=>a?.id===runner.actor),actor=job.target.actors[index];
 need(index>=0&&rec(actor.ports)&&job.target.actors.filter(a=>a?.id===runner.actor).length===1,
   "lower runner has no unique native port owner");
 const labels=new Set();let work=0;
 function charge(n=1){work+=n;need(work<=maxWork,"open-summary work budget exhausted");}
 for(const i of job.initial){
   need(Array.isArray(i?.delivered)&&Array.isArray(i.delivered[index])&&
     i.delivered[index].every(x=>typeof x==="string"),"invalid lower initial report alphabet");
   for(const x of i.delivered[index]){charge();labels.add(x);}
 }
 for(const cases of Object.values(job.target.delivery))for(const r of cases)for(const alt of r.alternatives)for(const m of alt){
   charge();
   if(m.actor===runner.actor){need(typeof m.report==="string","invalid addressed lower report");labels.add(m.report);}
 }
 const alphabet=[...labels].sort(),p=runner.program;
 need(exact(p,["start","rows"])&&Array.isArray(p.rows)&&p.rows.length>0&&p.rows.length<=4096&&
    nat(p.start)&&p.start<p.rows.length,"invalid lower private memory");
 const idx=i=>nat(i)&&i<p.rows.length;
 function validRow(r,limit,isFinal){
   need(exact(r,["command","after","on","final"])&&typeof r.final==="boolean"&&
     (r.command===null?r.after===null:(!r.final&&typeof r.command==="string"&&Object.hasOwn(actor.ports,r.command)&&limit(r.after))),
     "invalid lower command, authority or issue memory");
   need(exact(r.on,alphabet)&&alphabet.every(l=>limit(r.on[l])&&(!r.final||isFinal(r.on[l]))),
     "this summary profile requires a total lower transducer on the declared addressed alphabet");
   charge(alphabet.length+1);
 }
 for(const r of p.rows)validRow(r,idx,i=>p.rows[i]?.final===true);
 const binding=hash({world:job.worldDescription,actor,delivery:job.target.delivery,alphabet});
 const rowAt=(r,map)=>{charge(alphabet.length+1);return {final:r.final,command:r.command,
   after:r.after===null?null:map[r.after],on:Object.fromEntries(alphabet.map(l=>[l,map[r.on[l]]]))};};
 return {p,alphabet,binding,runnerDigest:hash(runner),actor:runner.actor,validRow,rowAt};
}
function recordDelivery(t){
 return rec(t)&&Object.values(t).every(rows=>Array.isArray(rows)&&rows.every(r=>rec(r)&&
   Array.isArray(r.alternatives)&&r.alternatives.every(ms=>Array.isArray(ms)&&ms.every(rec))));
}

function deriveOpenRunnerSummary(job,runner,{maxSummaryWork=2000000}={}){
 return protect(()=>{
   const m=boundary(clone(job),clone(runner),maxSummaryWork),p=m.p;
   // Deterministic partition refinement over original cuts. "Issue" is
   // not a report: preserve both transitions and keep finality observable.
   let pi=p.rows.map(()=>0);
   for(;;){
     const blocks=new Map();
     const next=p.rows.map((r,i)=>{
       const sig=json([pi[i],m.rowAt(r,pi)]);
       if(!blocks.has(sig))blocks.set(sig,blocks.size);
       return blocks.get(sig);
     });
     if(json(next)===json(pi))break;
     pi=next;
   }
   const rows=[];
   for(let i=0;i<p.rows.length;i++)if(!Object.hasOwn(rows,pi[i]))rows[pi[i]]=m.rowAt(p.rows[i],pi);
   return {status:"derived-open-runner-summary",summary:{kind:summaryKind,actor:m.actor,
     binding:m.binding,runnerDigest:m.runnerDigest,alphabet:m.alphabet,pi,
     program:{start:pi[p.start],rows}},sourceRows:p.rows.length,summaryRows:rows.length};
 });
}
function replayOpenRunnerSummary(job,runner,summary,{maxSummaryWork=2000000}={}){
 return protect(()=>{
   const m=boundary(clone(job),clone(runner),maxSummaryWork),s=clone(summary);
   const invalid=reason=>({status:"invalid-open-runner-summary",reason});
   if(!exact(s,["kind","actor","binding","runnerDigest","alphabet","pi","program"])||
      s.kind!==summaryKind||s.actor!==m.actor)return invalid("expected a cutwise lower runner witness");
   if(s.binding!==m.binding||s.runnerDigest!==m.runnerDigest||json(s.alphabet)!==json(m.alphabet))
     return {status:"stale-open-runner-summary",reason:"runner, joint native laws, ports or addressed alphabet changed"};
   const abs=s.program;
   if(!exact(abs,["start","rows"])||!Array.isArray(abs.rows)||!abs.rows.length||abs.rows.length>m.p.rows.length)
     return invalid("invalid summarized memory");
   const idx=i=>nat(i)&&i<abs.rows.length;
   if(!Array.isArray(s.pi)||s.pi.length!==m.p.rows.length||!Array.from(s.pi).every(idx)||
      new Set(s.pi).size!==abs.rows.length||abs.start!==s.pi[m.p.start])
     return invalid("row map must be total, onto, and start preserving");
   for(const r of abs.rows)m.validRow(r,idx,i=>abs.rows[i]?.final===true);
   for(let i=0;i<m.p.rows.length;i++){
     const projected=m.rowAt(m.p.rows[i],s.pi),r=abs.rows[s.pi[i]];
     if(projected.command!==r.command||projected.after!==r.after||projected.final!==r.final||
        m.alphabet.some(l=>projected.on[l]!==r.on[l]))
       return invalid("a native issue, finality or addressed report fails to commute with the row map");
   }
   return {status:"verified-open-runner-summary",sourceRows:m.p.rows.length,summaryRows:abs.rows.length};
 });
}

function combinedSketch(job,runner,summary,peers){
 need(exact(peers,["kind","actors"])&&peers.kind==="open-local-sketch/v1"&&rec(peers.actors)&&
   !Object.hasOwn(peers.actors,runner.actor),"upper sketch must not replace the fixed lower runner");
 need(job.target.actors.every(a=>a.id===runner.actor||Object.hasOwn(peers.actors,a.id))&&
   Object.keys(peers.actors).length===job.target.actors.length-1,"one sketch per other native participant required");
 const {start,rows}=summary.program;
 const low={start,rows:rows.map(r=>({final:r.final,issues:[{command:r.command,after:r.after}],
   reports:Object.fromEntries(Object.entries(r.on).map(([l,k])=>[l,[k]]))}))};
 return {kind:peers.kind,actors:{...peers.actors,[runner.actor]:low}};
}
function input(raw){
 const job=clone(raw);
 need(exact(job,["kind","assembly","runner","upperSketch","summary"])&&job.kind==="open-runner-assembly",
   "expected open-runner-assembly source");
 return job;
}
function originalGate(job,image,options){
 // A native refutation remains distinct from a missing proof and from
 // a semantically correct executable whose completion cannot be observed.
 const direct=checkOpenAssembly(job,image,options);
 if(direct.status==="open-assembly-rejected")return {status:"open-runner-native-refuted",native:direct};
 if(direct.status!=="verified-open-assembly")return unresolved("original primitive product check",{native:direct});
 const machine=installOpenAssembly(job,image,{maxStates:options?.maxStates,maxObservationPairs:options?.maxObservationPairs});
 if(machine.status!=="ready")return {status:"open-runner-native-install-unresolved",native:machine,semantic:direct};
 return {status:"verified-open-runner-native",native:direct,observability:machine.observability,machine};
}

function compileOpenRunnerAssembly(raw,options){
 return protect(()=>{
   const job=input(raw),{assembly,runner,upperSketch}=job;
   let s=job.summary;
   if(s===null){
     const r=deriveOpenRunnerSummary(assembly,runner,options);
     if(r.status!=="derived-open-runner-summary")return r;
     s=r.summary;
   }
   const proof=replayOpenRunnerSummary(assembly,runner,s,options);
   if(proof.status!=="verified-open-runner-summary")return proof;
   // The search only receives the lower quotient rows. Their commands
   // still have original effects and compete for actual scheduler cuts.
   const r=synthesizeOpenAssembly(assembly,combinedSketch(assembly,runner,s,upperSketch),options);
   if(r.status!=="open-assembly-synthesized")return {status:"open-runner-search-not-certified",search:r};
   const image={...r.image,actors:{...r.image.actors,[runner.actor]:clone(runner.program)}};
   const artifact={kind:artifactKind,source:hash(job),summary:s,image,imageDigest:hash(image)};
   const gate=checkPrepared(job,artifact,options);
   if(gate.status!=="verified-open-runner-image")return gate;
   return {status:"open-runner-assembly-compiled",artifact,summary:proof,
     summaryProduct:r.checked,nativeProduct:gate.native,synthesis:r.summary};
 });
}
function checkPrepared(job,a,options){
 if(!exact(a,["kind","source","summary","image","imageDigest"])||a.kind!==artifactKind)
   return {status:"invalid-open-runner-artifact"};
 if(a.source!==hash(job))return {status:"stale-open-runner-source"};
 if(a.imageDigest!==hash(a.image))return {status:"stale-open-runner-image"};
 if(job.summary!==null&&json(job.summary)!==json(a.summary))return {status:"stale-open-runner-summary"};
 const {assembly,runner,upperSketch}=job;
 const proof=replayOpenRunnerSummary(assembly,runner,a.summary,options);
 if(proof.status!=="verified-open-runner-summary")return proof;
 if(!rec(a.image?.actors)||!Object.hasOwn(a.image.actors,runner.actor)||
    json(a.image.actors[runner.actor])!==json(runner.program))
   return {status:"different-original-lower-runner"};
 const projected={...a.image,actors:{...a.image.actors,[runner.actor]:a.summary.program}};
 const membership=checkOpenAssemblySketchMembership(assembly,combinedSketch(assembly,runner,a.summary,upperSketch),projected,options);
 if(membership.status!=="open-assembly-image-in-sketch")return membership;
 const r=originalGate(assembly,a.image,options);
 if(r.status!=="verified-open-runner-native")return r;
 return {...r,status:"verified-open-runner-image",summary:proof};
}
function checkOpenRunnerAssembly(raw,artifact,options){
 return protect(()=>{const {machine:_m,...r}=checkPrepared(input(raw),clone(artifact),options);return r;});
}
function installOpenRunnerAssembly(raw,artifact,options){
 return protect(()=>{const r=checkPrepared(input(raw),clone(artifact),options);
   return r.status==="verified-open-runner-image"?r.machine:r;});
}

export {deriveOpenRunnerSummary,replayOpenRunnerSummary,compileOpenRunnerAssembly,checkOpenRunnerAssembly,installOpenRunnerAssembly};
