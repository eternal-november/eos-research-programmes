import {assemble} from "./world.mjs";
import {batteryFixture,batteryPresentation,parameters,runODE,minimumVoltage} from "./battery.mjs";
import {buildChecked,checkInstalled} from "./verify-installed.mjs";
import {buildValidated} from "./validated-build.mjs";
const load=1.9;
const {source,doctrine,...plant}=batteryFixture(load,{checkLegacyFloor:false});
const commands=plant.target.ports.map(p=>p.op);
const emitRaw=op=>op.startsWith("weak")||op.startsWith("strong")?["high","low"]:["null"];
plant.target.delivered=Object.fromEntries(commands.map(op=>[op,emitRaw(op).map(raw=>({raw,report:raw,delay:0}))]));
plant.premises=Object.fromEntries(["initial","mission",...commands.flatMap(op=>["world:"+op,"target:"+op])].map(k=>[k,"supply:"+load+":"+k]));
const serve=commands.filter(a=>a.startsWith("serve"));
const request=(normal,service)=>({...plant,specification:{procedure:source,score:0,floors:["0"],
 accept:["and",["field","b","bool"],["field","s","bool"]],
 during:[
 {commands:commands.filter(a=>a!=="idle"&&!serve.includes(a)),measure:minimumVoltage,relation:"at-least",limit:normal},
 {commands:serve,measure:minimumVoltage,relation:"at-least",limit:service}
 ]}});
const standard=request(3,3.15), built=buildChecked(standard), lower=request(3,3.13), easy=buildChecked(lower);
if(built.status!=="emitted"||easy.status!=="emitted"||
   checkInstalled(standard,built).status!=="verified-relative-to-premises"||
   checkInstalled(lower,easy).status!=="verified-relative-to-premises")
 throw Error("bound failed to reach checked synthesis");
const changed=checkInstalled(standard,{...easy,receipt:built.receipt});
const hard=request(3,3.5), cannot=buildChecked(hard);
if(cannot.status!=="uncertified"||!cannot.blocked.some(d=>d.obligation.measure===minimumVoltage)||
   !built.reasoning.effects.some(e=>e.obligations?.[0]?.endpoint==="lo"))
 throw Error("expected a generated lower-bound obligation and qualified refusal");
const evidenceGone={...plant.world,ops:{...plant.world.ops}};
for(const op of commands.filter(a=>a!=="idle"))evidenceGone.ops[op]=z=>plant.world.ops[op](z)?.map(([o,{edgeEvidence,...s}])=>[o,s])??null;
const noEvidence={...standard,world:evidenceGone};
const lost=buildChecked(noEvidence), diagnostic=checkInstalled(noEvidence,built,{diagnose:true});
if(lost.status!=="uncertified"||diagnostic.status!=="uncertified"||
 !lost.blocked.some(b=>b.status==="missing-evidence")||
 diagnostic.diagnostic?.classification!=="unjustified"||diagnostic.diagnostic.reason!=="missing-evidence"||
 diagnostic.diagnostic.interpretation!=="outer"||!diagnostic.diagnostic.trace.length)
 throw Error("unqualified answers passed as effects");
const decode=o=>JSON.stringify([String(o)]), stats=[];
for(const [config,artifact] of [[{normal:3,service:3.15},built],[{normal:3,service:3.13},easy]]) {
 let n=0;const choices=new Set();let min=Infinity,svc=Infinity;
 for(const h of [0,1])for(const a of parameters(h===0))for(const b of parameters(h===1))for(const noise of [-.11,.11]){
  const result=runODE(artifact.image,load,[a,b],noise,decode,config);
  if(!result.ok)throw Error("controller missed its stated requirement in independent model");
  n++;choices.add(result.trace[0]);min=Math.min(min,result.diag);svc=Math.min(svc,result.svc);
 }
 stats.push({config,n,first:[...choices],minimumNonserviceVoltage:min,minimumServiceVoltage:svc});
}
if(JSON.stringify(built.image)===JSON.stringify(easy.image)||changed.status!=="uncertified"||
   stats[1].minimumServiceVoltage>=3.15)
 throw Error("changing the requirement did not have a material checked effect "+JSON.stringify(stats));
console.log(JSON.stringify({schedules:stats,receiptSubstitution:changed.status,missingBound:lost.status,stronger:cannot.status}));

const misbound={...plant.world,ops:{...plant.world.ops}};
for(const op of serve){
 const index=op.endsWith("A")?0:1;
 const favorable=plant.world.ops[op](plant.initial[index])[0][1].edgeEvidence[minimumVoltage];
 misbound.ops[op]=z=>plant.world.ops[op](z)?.map(([label,s])=>[label,{...s,edgeEvidence:{[minimumVoltage]:favorable}}])??null;
}
const transplant=checkInstalled({...standard,world:misbound},{...easy,receipt:built.receipt});
if(transplant.status!=="uncertified"||!transplant.blocked.some(b=>b.status==="mismatched-evidence"))
 throw Error("bound from another actual input passed the installed check");

 
// Change the wiring part of the world while leaving the source, native
// target, and opaque pack law unchanged. The qualification must follow it.
const rewired=batteryFixture(load,{checkLegacyFloor:false,renameCells:{h:"pack-types",pB:"right-polarization",qB:"right-reserve"}});
const revisedInput={...standard,world:rewired.world,initial:rewired.initial};
const revised=buildChecked(revisedInput);
const changedScope=rewired.world.effectEvidence.strongB[minimumVoltage].before;
if(revised.status!=="emitted"||checkInstalled(revisedInput,revised).status!=="verified-relative-to-premises"||
   JSON.stringify(revised.image)!==JSON.stringify(built.image)||
   JSON.stringify(changedScope)!==JSON.stringify([["x","pack-types"],["x","right-polarization"],["x","right-reserve"]]))
 throw Error("qualification did not follow component wiring");
const oldScope={...rewired.world,effectEvidence:plant.world.effectEvidence};
const staleScope=buildChecked({...revisedInput,world:oldScope});
if(staleScope.status!=="uncertified"||!staleScope.blocked.some(b=>b.status==="mismatched-evidence"))
 throw Error("evidence was accepted against its old wiring");

// Scope ownership belongs to the component operation, not a spelling of the
// outer command. Exercise the assembler's boundary without a second plant.
const declared={contract:"conformance-bound",revision:"one",before:[["value"]],after:[]};
const primitive={read:["value"],write:[],effects:{cost:declared},run({value}){
 return [{label:"ack",patch:{},edgeEvidence:{cost:{...declared,operation:"local",measure:"cost",at:[value],lo:0,hi:0}}}];
}};
const modules={A:{local:primitive},B:{local:primitive}},bind={A:{value:"first"},B:{value:"second"}};
const assembled=parts=>assemble({modules,bind,sync:{outer:{with:parts,report:"A",joint:"product"}},semantics:"support"});
const alias=assembled([["A","local"]]);
const row=alias.world?.ops.outer({x:{first:7,second:9},w:1n,g:0})[0]?.[1]?.edgeEvidence.cost;
if(alias.status!=="checked"||row?.operation!=="outer"||row.at[0]!==7)
 throw Error("outer command did not preserve its qualified local producer");
const duplicate=assembled([["A","local"],["B","local"]]);
if(duplicate.status!=="unresolved"||!duplicate.holes.some(h=>h.sort==="unique effect-bound producer"))
 throw Error("independent producers were treated as a joint bound");

 
// Feed a JSON world to the same build entry as the manufacturing tables.
// The packs use registered laws; the duty component uses finite rows.
const presented=batteryPresentation(load,{checkLegacyFloor:false});
const {world:_installed,...sameSource}=standard;
const portable={...sameSource,worldDescription:JSON.parse(JSON.stringify(presented.worldDescription)),
 worldProviders:presented.worldProviders};
const linked=buildChecked(portable);
if(linked.status!=="emitted"||checkInstalled(portable,linked).status!=="verified-relative-to-premises"||
 JSON.stringify(linked.image)!==JSON.stringify(built.image))
 throw Error("mixed presented world did not produce the independently replayed controller");
const missingProviders=new Map(presented.worldProviders);
missingProviders.delete("thevenin:B:strongB");
const missingPrimitive=buildChecked({...portable,worldProviders:missingProviders});
const revisedWorld=structuredClone(portable.worldDescription);
revisedWorld.modules.B.strongB.provider.revision+=":different";
const changedPrimitive=buildChecked({...portable,worldDescription:revisedWorld});
for(const outcome of [missingPrimitive,changedPrimitive])
 if(outcome.status!=="unresolved"||!outcome.holes.some(h=>h.sort==="primitive implementation"&&h.module==="B"&&h.op==="strongB"))
  throw Error("missing provider or changed revision did not leave a typed world obligation");

const linkedLower={...portable,specification:lower.specification};
const linkedEasy=buildChecked(linkedLower);
if(linkedEasy.status!=="emitted"||checkInstalled(linkedLower,linkedEasy).status!=="verified-relative-to-premises"||
   JSON.stringify(linkedEasy.image)!==JSON.stringify(easy.image)||JSON.stringify(linkedEasy.image)===JSON.stringify(linked.image))
 throw Error("registered provider path ignored a changed source requirement");
const mismatchedProviders=new Map(presented.worldProviders);
const wrongSignature=mismatchedProviders.get("thevenin:B:strongB");
mismatchedProviders.set("thevenin:B:strongB",{...wrongSignature,read:{...wrongSignature.read,q:"closed-real-interval"}});
if(buildChecked({...portable,worldProviders:mismatchedProviders}).status!=="invalid-world"||
   buildValidated(portable).status!=="outside-validator-profile")
 throw Error("provider declaration crossed an unsupported interface");


// One local port's shared cell is inferred from a declared equality, not
// from solver behavior or from having a matching declared type.
const sharedHealth=structuredClone(portable.worldDescription);
delete sharedHealth.bind.B.health;
sharedHealth.sameCells=[[["A","health"],["B","health"]]];
const partialBattery={...portable,worldDescription:sharedHealth};
const sameBinding=buildChecked(partialBattery);
if(sameBinding.status!=="emitted"||checkInstalled(partialBattery,sameBinding).status!=="verified-relative-to-premises"||
   sameBinding.receipt?.wiringCompletion?.[0]?.cell!=="h"||
   JSON.stringify(sameBinding.image)!==JSON.stringify(linked.image))
 throw Error("the same-cell judgment did not preserve the shared hidden battery parameter");

// The local successor and observation law is unchanged. Only evidence
// acquisition is moved to the actual generated obligation.
const received=[];
const demand=batteryPresentation(load,{checkLegacyFloor:false,evidenceMode:"query",onEvidenceRequest:q=>received.push(q)});
const lazy={...portable,worldDescription:demand.worldDescription,worldProviders:demand.worldProviders};
const noGuards=structuredClone(lazy.specification);delete noGuards.during;
const quiet={...lazy,specification:noGuards};
const noQuery=buildChecked(quiet);
if(noQuery.status!=="emitted"||checkInstalled(quiet,noQuery).status!=="verified-relative-to-premises"||received.length!==0)
 throw Error("an absent source obligation still executed a bound query");
const asked=buildChecked(lazy);
const synthesisQueries=received.length;
if(asked.status!=="emitted"||!synthesisQueries||JSON.stringify(asked.image)!==JSON.stringify(linked.image))
 throw Error("demanded evidence did not recover the matched eager controller");
if(checkInstalled(lazy,asked).status!=="verified-relative-to-premises"||received.length<=synthesisQueries)
 throw Error("the installed check did not seek its own scoped evidence");
if(received.some(q=>Object.keys(q).sort().join(",")!=="after,before,contract,measure,operation,revision"||
    q.measure!==minimumVoltage||q.before.length!==3||q.after.length!==0))
 throw Error("opaque provider was passed more than its declared bound request");
const lazyLower={...lazy,specification:lower.specification};
const reselected=buildChecked(lazyLower);
if(reselected.status!=="emitted"||checkInstalled(lazyLower,reselected).status!=="verified-relative-to-premises"||
   JSON.stringify(reselected.image)!==JSON.stringify(linkedEasy.image))
 throw Error("query evidence failed to preserve the changed source's independently replayed controller");
function changedAnalyzers(rewrite) {
 const providers=new Map(demand.worldProviders);
 for(const [key,impl] of providers)if(impl.analyze&&key.includes(":serve"))
   providers.set(key,{...impl,analyze:q=>rewrite(impl.analyze(q))});
 return {...lazy,worldProviders:providers};
}
const denied=changedAnalyzers(()=>null);
const stale=changedAnalyzers(claim=>({...claim,revision:"earlier-bound"}));
for(const [world,reason] of [[denied,"missing-evidence"],[stale,"mismatched-evidence"]]){
 const proposal=buildChecked(world), fixed=checkInstalled(world,asked);
 if(proposal.status!=="uncertified"||fixed.status!=="uncertified"||
    !proposal.blocked.some(b=>b.status===reason)||!fixed.blocked.some(b=>b.status===reason))
  throw Error("missing or stale live analysis was certified: "+reason);
}
// An analysis response is not part of the installed instruction table.
if(JSON.stringify(asked.image).includes(minimumVoltage))
 throw Error("the controller gained an undeclared analysis observation");
console.log(JSON.stringify({deferredBound:{noSourceDemand:0,synthesisQueries,
  eagerImageMatched:true,withdrawn:"uncertified",wrongRevision:"uncertified"}}));

if(process.argv.includes("--bounded-table")){
 const {solveSMTTable}=await import("./solve-smt2.mjs");
 const bounded=x=>({...x,target:{...x.target,rowSemantics:"admitted-delivery",maxRows:6}});
 const api={solveTable:solveSMTTable};
 const envelope=bounded(lazy);
 const matched=buildChecked({...lazy,target:{...lazy.target,maxRows:6}});
 if(matched.status!=="emitted"||matched.image.rows.length!==6||
    checkInstalled({...lazy,target:{...lazy.target,maxRows:6}},matched).status!=="verified-relative-to-premises")
   throw Error("the matched exact-suffix comparison did not meet the same bound");
 const q0=received.length;
 const original=buildChecked(envelope,api);
 if(original.status!=="emitted"||checkInstalled(envelope,original).status!=="verified-relative-to-premises")
   throw Error("the full context graph did not validate on the same problem");
 const candidate=buildChecked(envelope,{...api,quotientContexts:true});
 if(candidate.metrics?.originalContexts!==original.metrics.contexts||
    !(candidate.metrics.contexts<original.metrics.contexts&&candidate.metrics.constraints<original.metrics.constraints))
   throw Error("the support quotient did not reduce the original obligation graph");
 if(candidate.status!=="emitted"||candidate.interpretation!=="outer"||
    candidate.guarantee!=="all-admitted-executions"||candidate.image.rows.length>6)
   throw Error("missing bound-qualified outer table: "+JSON.stringify(candidate));
 if(received.length<=q0)throw Error("constraint search ignored the demanded local analysis");
 const q1=received.length;
 if(checkInstalled(envelope,candidate).status!=="verified-relative-to-premises"||received.length<=q1)
   throw Error("installed check trusted the solver's prior evidence request");
 let runs=0;
 for(const h of [0,1])for(const a of parameters(h===0))for(const b of parameters(h===1))for(const noise of [-.11,.11]){
   if(![candidate,original].every(artifact=>runODE(artifact.image,load,[a,b],noise,decode,{normal:3,service:3.15}).ok))
     throw Error("compact conservative controller disagreed with the independent battery model");
   runs++;
 }
 for(const [config,reason] of [[denied,"missing-evidence"],[stale,"mismatched-evidence"]]){
   const changed=bounded(config), proposed=buildChecked(changed,{...api,quotientContexts:true}), fixed=checkInstalled(changed,candidate);
   if(proposed.status!=="uncertified"||fixed.status!=="uncertified"||
      !proposed.blocked.some(x=>x.status===reason)||!fixed.blocked.some(x=>x.status===reason))
     throw Error("unsupported provider crossed the bounded-table acceptance path: "+JSON.stringify({proposed,fixed}));
 }
 const noSolution=buildChecked({...envelope,target:{...envelope.target,maxRows:1}},{...api,quotientContexts:true});
 if(noSolution.status!=="uncertified")
   throw Error("a negative solver answer over an outer model became an impossibility");
 if(JSON.stringify(candidate.image).includes(minimumVoltage))
   throw Error("the installed controller could read analysis-only evidence");
 console.log(JSON.stringify({conservativeTable:{rows:candidate.image.rows.length,
   exactSuffixRows:matched.image.rows.length,runs,originalConstraints:original.metrics.constraints,...candidate.metrics,
   analyzerWithdrawal:"uncertified",wrongRevision:"uncertified",tooFewRows:noSolution.status}}));
}
