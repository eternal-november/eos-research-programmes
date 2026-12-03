import {buildValidated,validateEmitted} from "./validated-build.mjs";
import {readFileSync} from "node:fs";
import {buildChecked,checkInstalled} from "./verify-installed.mjs";
import {compileController,generate} from "./core.mjs";
import {deriveEventPullback} from "./event-pullback.mjs";
import {request,enumerate,manufactureBindings,manufactureWorld} from "./buridan.mjs";
const ip=request("inspect","paint",1601n),pi=request("paint","inspect",1601n);
const x=compileController(ip), y=compileController(pi),bestSwapped=compileController({...pi,doctrine:{...pi.doctrine,floors:[0n]}});
if(x.status!=="emitted"||y.status!=="unrealizable-within-source"||bestSwapped.status!=="emitted")throw Error("wrong source assessment");
const first=enumerate(x.program),second=enumerate(bestSwapped.program);
const strategies=(order,initialBlemish)=>Object.fromEntries(["s","r"].flatMap(bad=>["s","r"].map(ok=>[bad+ok,enumerate(null,{order,rule:{bad,ok}},null,null,initialBlemish).successes])));
const direct={inspectFirst:strategies(["i","p"]),paintFirst:strategies(["p","i"])};
if(x.plan.value[0]!==BigInt(first.successes)||Math.max(...Object.values(direct.inspectFirst))!==first.successes||first.successes!==1843)throw Error("published repro");
if(bestSwapped.plan.value[0]!==BigInt(second.successes)||Math.max(...Object.values(direct.paintFirst))!==second.successes||second.successes!==1330)throw Error("swapped repro");
const badRow=x.program.rows.slice(), original=badRow[x.program.start];
const exits={...original.exits}; delete exits.bad;
badRow[x.program.start]={...original,exits};
if(enumerate({...x.program,rows:badRow}).status!=="outside-contract")throw Error("generated branch bypassed");

// Apply the generated events to two fixed contingent continuations without
// invoking search. The source replay separately checks both fixed policies.
function fixedContinuationScore(reasoning,input,disposition){
 function backward(node,population,seen){
   if(node.kind==="terminal")
    return population.reduce((score,{state})=>score+state.w*input.doctrine.score(state.x),0n);
   if(node.kind==="alternatives"){
    const selected=node.terms.length===1?node.terms[0]:
     node.terms.find(term=>term.name===disposition[seen]);
    if(!selected)throw Error("not an authored continuation");
    return backward(selected,population,seen);
   }
   const step=deriveEventPullback(input.world,node,input.semantics,1);
   const answer=step(population,(report,next)=>backward(node.next,next,node.name==="inspect"?report:seen),
    family=>family.reduce((score,[,value])=>score+value,0n));
   if(answer.status!=="applied")throw Error("could not apply generated transformer");
   return answer.value;
 }
 return backward(reasoning.root,input.initial.map(state=>({state,remaining:[]})),undefined);
}
const fixedWorldReasoning=generate(ip.world,ip.source);
const fixedScores=[{bad:"reject",ok:"ship"},{bad:"ship",ok:"ship"}]
 .map(rule=>fixedContinuationScore(fixedWorldReasoning,ip,rule));
if(fixedScores[0]!==BigInt(direct.inspectFirst.rs)||
   fixedScores[1]!==BigInt(direct.inspectFirst.ss)||fixedScores[0]===fixedScores[1])
 throw Error("generated backward operation did not transport the distinct continuations");

const simple=direct.inspectFirst.ss;
if(simple>=1601||first.successes<=simple)throw Error("trivial baseline");
console.log(JSON.stringify({publishedAuthoredOrder:first,matchedPaintFirst:second,publishedThresholdReordered:y.status,matchedEnumeration:direct,removedBranch:"rejected"}));

const openWiring=request("inspect","paint",1601n,{...manufactureBindings,inspection:{}});
const miswired=compileController(request("paint","inspect",1601n,{...manufactureBindings,inspection:{indexed:"flaw"}}));
if(openWiring.status!=="unresolved"||openWiring.holes[0].slot!=="indexed"||miswired.status!=="emitted"||
   miswired.plan.value[0]!==1843n||enumerate(miswired.program).successes!==1330)
 throw Error("wrong sensor wiring not distinguished from physical execution");

const revise=()=>structuredClone(manufactureWorld);
const incomplete=revise();
incomplete.modules.inspection.read.cases.pop();
const missing=request("inspect","paint",1601n,manufactureBindings,incomplete);
if(missing.status!=="unresolved"||!missing.holes.some(h=>h.sort==="world-kernel-cases"&&h.op==="read"))
 throw Error("unmodeled outcome was mistaken for a disabled action");
const inconsistent=revise();
inconsistent.modules.inspection.read.cases[1].outcomes[0].mass="8";
if(request("inspect","paint",1601n,manufactureBindings,inconsistent).status!=="invalid-world")
 throw Error("nonconserving supplied world was admitted");
const blind=revise();
blind.modules.inspection.read.cases[1].outcomes=[{mass:"10",label:"ok",patch:{}}];
if(compileController(request("inspect","paint",1601n,manufactureBindings,blind)).status!=="unrealizable-within-source")
 throw Error("changed kernel did not change what the specification can achieve");

const specification=JSON.parse(readFileSync(new URL("./manufacture-specification.json",import.meta.url),"utf8"));
// Same authored source interpreter and target addresses. Only the existing
// target runtime's batch framing separates its event stream from the image.
const framed=(step,event)=>JSON.stringify([event]);
const deliver=raw=>({raw,report:raw,delay:0});
const operations=ip.target.ports.map(p=>p.op);
const positions=["initial","mission",...operations.flatMap(op=>["world:"+op,"target:"+op])];
const described={
 worldDescription:manufactureWorld,specification,initial:ip.initial,
 semantics:ip.semantics,interpretation:ip.interpretation,
 target:{...ip.target,delivered:Object.fromEntries(operations.map(op=>[op,(op==="inspect"?["bad","ok"]:["ack"]).map(deliver)]))},
 premises:Object.fromEntries(positions.map(position=>[position,"manufacturing:"+position]))
};
const checked=buildChecked(described);
if(checked.status!=="emitted"||checkInstalled(described,checked).status!=="verified-relative-to-premises"||
   checked.claimed[0]!=="1843"||enumerate(checked.image,null,framed).successes!==1843)
 throw Error("world and specification did not meet on the checked path");
const silent=structuredClone(checked);
delete silent.image.rows[silent.image.start].exits[framed(0,"bad")];
const missingBranch=checkInstalled(described,silent,{diagnose:true});
if(missingBranch.status!=="invalid-image"||missingBranch.diagnostic?.reason!=="missing-delivered-branch"||
   JSON.stringify(missingBranch.diagnostic.trace)!==JSON.stringify([{command:"inspect",port:"i",report:framed(0,"bad")}])||
   enumerate(silent.image,null,framed).status!=="outside-contract")
 throw Error("missing delivered branch was not witnessed at the actual observation");

const implicit=revise();
delete implicit.bind.inspection.indexed;
implicit.sameCells=[[["inspection","indexed"],["robot","blemish"]]];
const partialInput={...described,worldDescription:implicit};
const completed=buildChecked(partialInput);
const links=completed.receipt?.wiringCompletion;
if(completed.status!=="emitted"||JSON.stringify(completed.image)!==JSON.stringify(checked.image)||
   checkInstalled(partialInput,completed).status!=="verified-relative-to-premises"||
   links?.[0]?.cell!=="blemish"||links[0].module!=="inspection")
 throw Error("explicit wiring equation did not justify the same executed controller");
const unanchored=structuredClone(implicit);delete unanchored.bind.robot.blemish;
const conflicting=structuredClone(implicit);conflicting.bind.inspection.indexed="flaw";
if(buildChecked({...described,worldDescription:unanchored}).status!=="unresolved"||
   buildChecked({...described,worldDescription:conflicting}).status!=="invalid-world")
 throw Error("partial wiring, inconsistent wiring, and independent certification were conflated");

const renamed=revise();
for(const segment of renamed.modules.inspection.read.cases)for(const outcome of segment.outcomes)
 outcome.label=outcome.label==="bad"?"ok":"bad";
const changed={...described,worldDescription:renamed};
const after=buildChecked(changed);
const revisedFraming=(step,event)=>framed(step,step===0?(event==="bad"?"ok":"bad"):event);
const oldScore=enumerate(checked.image,null,revisedFraming).successes;
const rebound=checkInstalled(changed,{...checked,receipt:after.receipt},{diagnose:true});
if(after.status!=="emitted"||checkInstalled(changed,after).status!=="verified-relative-to-premises"||
   enumerate(after.image,null,revisedFraming).successes!==1843||
   oldScore!==57||checkInstalled(changed,checked).status!=="stale-premises"||
   rebound.status!=="threshold-failed"||rebound.value[0]!==String(oldScore)||
   rebound.diagnostic?.classification!=="aggregate"||Object.hasOwn(rebound.diagnostic,"trace")||
   rebound.diagnostic.scenarios[0].score!==String(oldScore)||rebound.diagnostic.scenarios[0].floor!==specification.floors[0])
 throw Error("the certificate ignored the world actually used");
if(buildChecked({...described,worldDescription:incomplete}).status!=="unresolved")
 throw Error("checked path turned a world hole into a result");
console.log(JSON.stringify({jointSource:checked.claimed[0],renamedReport:{old:oldScore,new:Number(after.claimed[0])}}));


// Renaming reports without changing which observation is read must not change
// control or its independently replayed score, even across JSON printers.
const reportLabels={bad:"hold\t\f",ok:"pass \"é🙂\" \\\u0001"};
const relabeled=structuredClone(described);
for (const rule of relabeled.target.delivered.inspect) rule.report=reportLabels[rule.raw];
const relabeledBuild=buildChecked(relabeled);
const relabeledFraming=(step,event)=>framed(step,step===0?reportLabels[event]:event);
if(relabeledBuild.status!=="emitted"||relabeledBuild.claimed[0]!=="1843"||
   checkInstalled(relabeled,relabeledBuild).status!=="verified-relative-to-premises"||
   enumerate(relabeledBuild.image,null,relabeledFraming).successes!==1843)
 throw Error("report relabeling changed the score or dispatch");


// Same authored world and disposition, but the inspection result does not
// reach the controller until the disposition itself has finished.
const delayed=structuredClone(described);
for(const rule of delayed.target.delivered.inspect)rule.delay=2;
delayed.target.delivered.paint[0].report=null;
const lateStrong=buildChecked(delayed);
if(lateStrong.status!=="unrealizable-within-source")
 throw Error("late observation reached a decision that precedes it");
const lowerFloor=structuredClone(delayed);
lowerFloor.specification.floors=["1300"];
const lateImage=buildChecked(lowerFloor);
const delayedReplay=enumerate(lateImage.image,null,(()=>{
 let reading;
 return (step,raw)=>{
   if(step===0)reading=raw;
   return JSON.stringify(step<2?[]:step===2?[reading,raw]:[raw]);
 };
})());
if(lateImage.status!=="emitted"||lateImage.claimed[0]!=="1330"||
   checkInstalled(lowerFloor,lateImage).status!=="verified-relative-to-premises"||
   delayedReplay.successes!==1330)
 throw Error("checked path or independent runtime mishandled command-cut delivery");


// The hidden group changes the modeled relation between physical flaw and
// initial blemish. The sensor law, command model and source order stay fixed.
const groups=described.initial.flatMap(atom=>[
 {...atom,w:9n*atom.w},{...atom,g:1,x:{...atom.x,blemish:!atom.x.blemish}}
]);
const withGroups=(initial,floors)=>({...described,initial,
 specification:{...described.specification,floors}});
const separate=withGroups(groups,["14409","1601"]);
const lowerBoth=withGroups(groups,["11700","1300"]);
const population=group=>groups.filter(x=>x.g===group).map(x=>({...x,g:0}));
const normalGroup=buildChecked(withGroups(population(0),["14409"]));
const reverseGroup=buildChecked(withGroups(population(1),["1601"]));
const pooled=withGroups(groups.map(x=>({...x,g:0})),["16010"]);
const pooledImage=buildChecked(pooled), bothImage=buildChecked(lowerBoth);
const replayGroup=(image,g)=>enumerate(image,null,framed,null,g===0?undefined:flaw=>!flaw).successes;
const independentGroupValues=image=>[9*replayGroup(image,0),replayGroup(image,1)].map(String);
const independentReverse=strategies(["i","p"],flaw=>!flaw);
if(Object.keys(independentReverse).some(k=>direct.inspectFirst[k]>=1601&&independentReverse[k]>=1601))
 throw Error("independent fixed-policy search found a shared high-score controller");
if([normalGroup,reverseGroup,pooledImage,bothImage].some(r=>r.status!=="emitted")||
   buildChecked(separate).status!=="unrealizable-within-source")
 throw Error("the same controller was allowed to choose by hidden scenario");
const actionsOf=image=>Object.fromEntries(Object.entries(image.rows[image.start].exits)
 .map(([report,next])=>[JSON.parse(report)[0],image.rows[image.rows[next].exits['["ack"]']].port]));
if(JSON.stringify(actionsOf(normalGroup.image))===JSON.stringify(actionsOf(reverseGroup.image))||
   replayGroup(normalGroup.image,0)!==1843||replayGroup(reverseGroup.image,1)!==1767||
   replayGroup(pooledImage.image,1)>=1601||
   String(independentGroupValues(pooledImage.image).map(Number).reduce((a,b)=>a+b,0))!==pooledImage.claimed[0]||
   independentGroupValues(bothImage.image).join()!==bothImage.claimed.join()||
   bothImage.claimed.join()!=="11970,1330")
 throw Error("native replay did not distinguish pooled and conditional scores");

// A failed paint can retain the normal acknowledgement. A weighted end
// score may accept anyway; a cut invariant must protect those histories too.
const cut=structuredClone(described);
cut.specification.invariant=["or",["not",["field","processed","bool"]],["field","painted","bool"]];
const preservedCut=structuredClone(described);
preservedCut.specification.invariant=["or",["not",["field","notified","bool"]],["field","processed","bool"]];
const absentCutField=structuredClone(cut);
absentCutField.specification.invariant=["field","unmodeled","bool"];
if(buildChecked(cut).status!=="unrealizable-within-source"||
   buildChecked(preservedCut).status!=="emitted"||
   buildChecked(absentCutField).status!=="unresolved")
 throw Error("source invariant shed positive mass or invented a world field");

// The world, reports and source are identical in both target runs. Only
// the resident row limit changes. Enumerate the four source-level policies
// independently; their row counts follow from this fixed interface's shape.
const rowInput=maxRows=>{
 const input=structuredClone(described);
 input.specification.floors=["1300"];
 input.target.maxRows=maxRows;
 return input;
};
const small=rowInput(5), roomy=rowInput(7);
const compact=buildChecked(small), room=buildChecked(roomy);
const directRows=Object.entries(direct.inspectFirst).map(([decisions,score])=>({
 decisions, score, rows:decisions[0]===decisions[1]?5:7
}));
const matchedBest=limit=>Math.max(...directRows.filter(x=>x.rows<=limit).map(x=>x.score));
const roomyReplay=enumerate(room.image,null,framed), compactReplay=enumerate(compact.image,null,framed);
const compactForHighFloor=structuredClone(small);
compactForHighFloor.specification.floors=["1601"];
const misses=buildChecked(compactForHighFloor);
if(room.status!=="emitted"||compact.status!=="emitted"||room.image.rows.length!==7||compact.image.rows.length!==5||
   room.claimed[0]!=="1843"||compact.claimed[0]!=="1330"||
   roomyReplay.successes!==matchedBest(7)||compactReplay.successes!==matchedBest(5)||
   checkInstalled(roomy,room).status!=="verified-relative-to-premises"||
   checkInstalled(small,compact).status!=="verified-relative-to-premises"||
   checkInstalled(small,{...room,receipt:compact.receipt}).status!=="target-storage-exceeded"||
   misses.status!=="no-realization-in-exact-suffix-layout"||misses.smallestPassingRows!==7)
 throw Error("planning discarded a valid smaller realization or accepted one that cannot be installed");
console.log(JSON.stringify({targetRows:{roomy:roomyReplay.successes,compact:compactReplay.successes,matched:directRows}}));

// Existing manufacturing components, with a development-only synchronous
// witness for the paint command. Retain the original 19/20 paint law.
const coupled=structuredClone(described);
coupled.initial=described.initial.map(a=>({...a,w:2n*a.w}));
coupled.specification.procedure.terms.shift(); // the simultaneous witness supplies the cue
coupled.specification.floors=["3770"];
const model=coupled.worldDescription, paint=model.modules.robot.paint;
paint.sample=["available","flag"];paint.scale="1";
paint.cases=[false,true].flatMap(processed=>[false,true].map(available=>({
 when:{processed,available},outcomes:[{mass:"1",label:"ack",patch:!processed&&available?{painted:true,blemish:false}:{}}]
})));
model.modules.witness={sense:{read:{surface:"flag"},write:{},scale:"1",sample:["available","flag"],
 cases:[false,true].flatMap(surface=>[false,true].map(available=>({
   when:{surface,available},outcomes:[{mass:"1",patch:{},label:available?(surface?"marked":"clear"):"blank"}]
 }))) }};
model.bind.witness={surface:"blemish"};
const draw={sort:"flag",scale:"20",weights:[{value:false,mass:"1"},{value:true,mass:"19"}]};
model.sync.paint={joint:"named-draw-product",draws:{pulse:draw},with:[["robot","paint","pulse"],["witness","sense","pulse"]],report:"witness"};
coupled.target.delivered.paint=["marked","clear","blank"].map(deliver);
// Change only the wiring of the noise source, not the conditional tables,
// marginals, timings, initial population or high source floor.
const separated=structuredClone(coupled);
separated.worldDescription.sync.paint.draws.separate=structuredClone(draw);
separated.worldDescription.sync.paint.with[1][2]="separate";
const lowerJoint=structuredClone(separated);lowerJoint.specification.floors=["3700"];
const sharedImage=buildChecked(coupled), separateImage=buildChecked(lowerJoint);

function replayDraw(independent,image,rule){
 let exact=0;
 for(const flaw of [false,true])for(let first=0;first<20; ++first)for(let second=0;second<20; ++second){
   const painted=first<19,seen=(independent?second:first)<19;
   const report=seen?(flaw?"marked":"clear"):"blank";
   let action;
   if(image){
    const row=image.rows[image.start], decision=image.rows[row.exits[framed(0,report)]];
    const notify=image.rows[decision.exits[framed(1,"ack")]];
    if(row.port!=="p"||!["s","r"].includes(decision.port)||notify.port!=="n"||
       image.rows[notify.exits[framed(2,"ack")]].done!==true)throw Error("invalid source execution");
    action=decision.port;
   } else action=rule[report];
   if(painted&&(action==="r")===flaw)exact+=flaw?3:7;
 }
 return exact;
}
const allRules=["s","r"].flatMap(marked=>["s","r"].flatMap(clear=>["s","r"].map(blank=>({marked,clear,blank}))));
const maxDrawScore=independent=>Math.max(...allRules.map(rule=>replayDraw(independent,null,rule)));
const unknownDraw=structuredClone(coupled);delete unknownDraw.worldDescription.sync.paint.draws.pulse;
const unboundDraw=structuredClone(coupled);unboundDraw.worldDescription.sync.paint.with[1].pop();
if(sharedImage.status!=="emitted"||separateImage.status!=="emitted"||
   checkInstalled(coupled,sharedImage).status!=="verified-relative-to-premises"||
   checkInstalled(lowerJoint,separateImage).status!=="verified-relative-to-premises"||
   replayDraw(false,sharedImage.image)!==3800||replayDraw(true,separateImage.image)!==3743||
   replayDraw(true,sharedImage.image)>=3770||
   maxDrawScore(false)!==3800||maxDrawScore(true)!==3743||
   buildChecked(separated).status!=="unrealizable-within-source"||
   buildChecked(unboundDraw).status!=="unresolved"||
   !["unresolved","invalid-world"].includes(buildChecked(unknownDraw).status))
 throw Error("fresh joint evidence was treated as independent or admitted when it was not supplied");
console.log(JSON.stringify({sameMarginals:{shared:3800,separate:3743,unchangedFloor:3770}}));

// Author an open kernel case; do not replace it by a disabled row.
// Its missing probability law can matter to ship, never to reject.
const unknownShipping=structuredClone(described);
const shipping=unknownShipping.worldDescription.modules.robot.ship;
shipping.openCases=true;
shipping.cases=shipping.cases.filter(row=>!row.when.flaw||row.when.processed);
const lowShipping=structuredClone(unknownShipping);lowShipping.specification.floors=["500"];
const safeShipping=buildChecked(lowShipping),blockedShipping=buildChecked(unknownShipping);
const disabledShipping=structuredClone(unknownShipping);
const specifiedShip=disabledShipping.worldDescription.modules.robot.ship;
delete specifiedShip.openCases;
specifiedShip.cases.push({when:{flaw:true,processed:false},disabled:true});
const lowDisabled=structuredClone(disabledShipping);lowDisabled.specification.floors=["500"];
const noShip=buildChecked(lowDisabled);
const flags=result=>result?.some(h=>h.requires?.sort==="world-kernel-case"&&h.requires.component==="robot"&&
 h.requires.operation==="ship"&&h.requires.arguments.flaw===true&&h.requires.arguments.processed===false);
if(safeShipping.status!=="emitted"||safeShipping.claimed[0]!=="570"||!flags(safeShipping.deferred)||
   enumerate(safeShipping.image,null,framed).successes!==570||
   checkInstalled(lowShipping,safeShipping).status!=="verified-relative-to-premises"||
   blockedShipping.status!=="unresolved"||!flags(blockedShipping.holes)||
   checkInstalled(lowShipping,{...checked,receipt:safeShipping.receipt}).status!=="unresolved"||
   noShip.status!=="emitted"||JSON.stringify(noShip.image)!==JSON.stringify(safeShipping.image)||
   buildChecked(disabledShipping).status!=="unrealizable-within-source"||
   buildChecked(described).claimed[0]!=="1843")
 throw Error("missing world case was disabled, invented, or needed by the supposedly known policy");
console.log(JSON.stringify({openShipping:{knownScore:570,completeScore:1843,highWhileOpen:blockedShipping.status}}));

// Now forget *probabilities*, not joint support. These are possible draws,
// with no scales or row weights. The mission is no longer a score floor.
function asSupport(problem,interpretation="exact"){
 const input=structuredClone(problem);
 input.semantics="support";input.interpretation=interpretation;
 input.worldDescription.semantics="support";
 for(const cmds of Object.values(input.worldDescription.modules))for(const cmd of Object.values(cmds)){
  delete cmd.scale;
  for(const row of cmd.cases)if(row.outcomes){
   row.outcomes=row.outcomes.filter(o=>BigInt(o.mass)>0n);
   for(const out of row.outcomes)delete out.mass;
  }
 }
 for(const syn of Object.values(input.worldDescription.sync))if(syn.draws)
  for(const [name,law] of Object.entries(syn.draws))
   syn.draws[name]={sort:law.sort,values:law.weights.filter(r=>BigInt(r.mass)>0n).map(r=>r.value)};
 input.initial=input.initial.map(a=>({...a,w:1n}));
 input.specification.score=0;input.specification.floors=["0"];
 input.specification.accept=["or",["not",["field","painted","bool"]],["field","notified","bool"]];
 return input;
}
const sureCoupled=asSupport(coupled), sureSeparated=asSupport(separated), outside=asSupport(separated,"outer");
function directSure(split,image,rule){
 for(const flaw of [false,true])for(const painted of [false,true])for(const independent of [false,true]){
   const seen=split?independent:painted, report=seen?(flaw?"marked":"clear"):"blank";
   let action;
   if(image){
    const row=image.rows[image.start],next=image.rows[row.exits[framed(0,report)]];
    const notify=image.rows[next.exits[framed(1,"ack")]];
    if(row.port!=="p"||!["s","r"].includes(next.port)||notify.port!=="n"||
       !image.rows[notify.exits[framed(2,"ack")]]?.done)throw Error("robust source execution changed");
    action=next.port;
   }else action=rule[report];
   if(painted&&(action==="r")!==flaw)return false;
 }
 return true;
}
const sure=buildChecked(sureCoupled), unsure=buildChecked(sureSeparated), onlyOuter=buildChecked(outside);
const noScores=structuredClone(sureCoupled);noScores.specification.score=["indicator",["field","notified","bool"]];
if(sure.status!=="emitted"||sure.claimed[0]!=="0"||checkInstalled(sureCoupled,sure).status!=="verified-relative-to-premises"||
   !directSure(false,sure.image)||directSure(true,sure.image)||!allRules.some(r=>directSure(false,null,r))||
   allRules.some(r=>directSure(true,null,r))||unsure.status!=="unrealizable-within-source"||
   onlyOuter.status!=="uncertified"||buildChecked(noScores).status!=="unresolved")
 throw Error("sure control counted possibilities as rewards or lost the joint support");
console.log(JSON.stringify({sureSupport:{shared:!directSure(true,sure.image)&&directSure(false,sure.image),
 separated:unsure.status,enclosureOnly:onlyOuter.status}}));

if(process.argv.includes("--bounded-table")){
 const {solveSMTTable}=await import("./solve-smt2.mjs");
 const finiteRows=input=>({...input,target:{...input.target,maxRows:6,rowSemantics:"admitted-delivery"}});
 const shared=finiteRows(sureCoupled), split=finiteRows(sureSeparated);
 const measured=buildChecked(shared,{solveTable:solveSMTTable});
 const unquotientedFailure=buildChecked(split,{solveTable:solveSMTTable});
 const candidate=buildChecked(shared,{solveTable:solveSMTTable,quotientContexts:true});
 const missed=buildChecked(split,{solveTable:solveSMTTable,quotientContexts:true});
 if(measured.status!=="emitted"||checkInstalled(shared,measured).status!=="verified-relative-to-premises"||
    !directSure(false,measured.image)||unquotientedFailure.status!=="no-table-proposed"||
    candidate.metrics?.originalContexts!==measured.metrics.contexts||
    !(candidate.metrics.contexts<measured.metrics.contexts&&candidate.metrics.constraints<measured.metrics.constraints))
   throw Error("the quotient did not reduce the matched original problem");
 if(candidate.status!=="emitted"||checkInstalled(shared,candidate).status!=="verified-relative-to-premises"||
    !directSure(false,candidate.image)||directSure(true,candidate.image)||missed.status!=="no-table-proposed")
   throw Error("generated table constraints do not preserve the authored shared-draw law");
 if(validateEmitted(shared,candidate.image).status!=="outside-validator-profile")
   throw Error("unsupported target semantics entered the exact-branch Lean route");
 if(checkInstalled(split,candidate).status!=="stale-premises")
   throw Error("different world law silently accepted an old receipt");
 const transposed=structuredClone(candidate);
 const exits=transposed.image.rows[transposed.image.start].exits;
 const mark=framed(0,"marked"),clear=framed(0,"clear");
 [exits[mark],exits[clear]]=[exits[clear],exits[mark]];
 if(checkInstalled(shared,transposed).status==="verified-relative-to-premises"||directSure(false,transposed.image))
   throw Error("a swapped observation passed acceptance");
 console.log(JSON.stringify({boundedTable:{shared:candidate.image.rows.length,split:missed.status,
    independentlyReplayed:true,originalConstraints:measured.metrics.constraints,...candidate.metrics}}));
}


if(process.argv.includes("--authored-reports")){
 const {act,sq}=await import("./core.mjs");
 const {solveSMTTable}=await import("./solve-smt2.mjs");
 const disposition={op:"choose",names:["ship","reject"]};
 const initial={...described,specification:{...described.specification,floors:["1300"],
   procedure:sq(act("inspect"),act("paint"),act("ship"),act("notify"))}};
 const old=buildChecked(initial);
 if(old.status!=="emitted"||old.claimed[0]!=="1330"||
    checkInstalled(initial,old).status!=="verified-relative-to-premises"||enumerate(old.image,null,framed).successes!==1330)
   throw Error("matched old controller was not a passing alternative");
 const receive={op:"receive",command:"inspect",cases:[
   {report:["bad"],then:sq(act("paint"),act("reject"))},
   {report:["ok"],then:sq(act("paint"),disposition)}
 ]};
 const author={...initial,specification:{...initial.specification,procedure:sq(receive,act("notify"))}};
 const selected=buildChecked(author);
 if(selected.status!=="emitted"||selected.claimed[0]!=="1843"||
    checkInstalled(author,selected).status!=="verified-relative-to-premises"||
    enumerate(selected.image,null,framed).successes!==1843||
    checkInstalled(author,{...old,receipt:selected.receipt}).status!=="invalid-image"||
    validateEmitted(author,selected.image).status!=="outside-validator-profile")
   throw Error("authored disposition disappeared into the score objective");
 const missing=structuredClone(author);missing.specification.procedure.terms[0].cases.pop();
 const withheld=buildChecked(missing);
 if(withheld.status!=="unresolved"||
    !withheld.holes.some(h=>h.requires.sort==="authored continuation"&&h.requires.report===framed(0,"ok")))
   throw Error("a missing case was treated as a synthesized choice");
 const withDefault=structuredClone(missing);
 withDefault.specification.procedure.terms[0].otherwise=sq(act("paint"),disposition);
 if(buildChecked(withDefault).status!=="emitted")throw Error("explicit authored default was ignored");
 const duplicate=structuredClone(author);
 duplicate.specification.procedure.terms[0].cases.push(duplicate.specification.procedure.terms[0].cases[0]);
 if(buildChecked(duplicate).status!=="invalid-specification")throw Error("overlapping authored cases silently resolved");
 const late=structuredClone(author);
 for(const rule of late.target.delivered.inspect)rule.delay=2;
 if(!buildChecked(late).holes?.some(h=>h.requires.sort==="authored continuation"&&h.requires.report==="[]"))
   throw Error("authored procedure gained access to a report not yet delivered");

 const sureAuthor={...sureCoupled,target:{...sureCoupled.target,maxRows:6,rowSemantics:"admitted-delivery"},
   specification:{...sureCoupled.specification,procedure:sq({op:"receive",command:"paint",cases:[
     {report:["marked"],then:act("reject")},{report:["clear"],then:act("ship")}
   ],otherwise:disposition},act("notify"))}};
 const table=buildChecked(sureAuthor,{solveTable:solveSMTTable,quotientContexts:true});
 if(table.status!=="emitted"||checkInstalled(sureAuthor,table).status!=="verified-relative-to-premises"||
    !directSure(false,table.image)||directSure(true,table.image))
   throw Error("the other synthesis path did not consume the authored continuations");
 const incomplete=structuredClone(sureAuthor);
 delete incomplete.specification.procedure.terms[0].otherwise;
 const blocked=buildChecked(incomplete,{solveTable:solveSMTTable});
 if(blocked.status!=="unresolved"||
    !blocked.holes.some(h=>h.requires.sort==="authored continuation"&&h.requires.report===framed(0,"blank")))
   throw Error("the table path silently discharged a missing branch");
 console.log(JSON.stringify({authoredReports:{oldAggregate:old.claimed[0],newAggregate:selected.claimed[0],
   oldReceiptSubstitution:"invalid-image",lateObservation:"unresolved",supportReplay:table.image.rows.length}}));
}
if(process.argv.includes("--portable")){
 const {checkPortable}=await import("./check-portable.mjs");
 const result=await checkPortable(described,{
   score:1843,replay:image=>enumerate(image,null,framed).successes,rejection:"threshold-failed",
   driver:address=>address==="i"?["bad"]:["ack"],
   mutate:image=>{const row=image.rows.find(x=>x.port==="r");if(!row)throw Error("missing test branch");row.port="s";}
 });
 if(result.liveCommands.join()!=="i,p,r,n")throw Error("portable runtime ignored the live inspection report");
 const compactJob={...sureCoupled,target:{...sureCoupled.target,maxRows:5,rowSemantics:"admitted-delivery"}};
 const compactRun=await checkPortable(compactJob,{
   table:true,score:0,replay:image=>directSure(false,image)?0:-1,rejection:"invalid-image",
   driver:address=>[address==="p"?"marked":"ack"],
   mutate:image=>{const row=image.rows[image.rows[image.start].exits[framed(0,"marked")]];row.port="s";}
 });
 if(compactRun.liveCommands.join()!=="p,r,n")throw Error("guarded file stream did not execute compact controller");
 console.log(JSON.stringify({...result,compact:{commands:compactRun.liveCommands,changedImage:compactRun.changedImage}}));
}
if(process.argv.includes("--validated")){
 const options={lean:process.env.LEAN??"lean"};
 const vector=validateEmitted(lowerBoth,bothImage.image,options);
 const wrongGuarantee=validateEmitted(separate,pooledImage.image,options);
 const missingGroup=validateEmitted(withGroups(population(0),["0","0"]),normalGroup.image,options);
 if(vector.status!=="validated"||vector.values?.join()!=="11970,1330"||
    wrongGuarantee.status!=="validator-rejected"||!wrongGuarantee.reason.includes("threshold")||
    missingGroup.status!=="validator-rejected"||!missingGroup.reason.includes("invalidKernel"))
   throw Error("independent validator pooled groups or certified an absent scenario");

 const lateAccepted=validateEmitted(lowerFloor,lateImage.image,options);
 const lateRejected=validateEmitted(delayed,lateImage.image,options);
 const oldImageRejected=validateEmitted(lowerFloor,checked.image,options);
 if(lateAccepted.status!=="validated"||lateAccepted.value!=="1330"||
    lateRejected.status!=="validator-rejected"||!lateRejected.reason.includes("threshold")||
    oldImageRejected.status!=="validator-rejected"||!oldImageRejected.reason.includes("badBranch"))
   throw Error("independent checker changed the meaning of late observations");

 const encoded=validateEmitted(relabeled,relabeledBuild.image,options);
 if(encoded.status!=="validated"||encoded.value!=="1843")
   throw Error("validator and runtime disagree on event framing: "+JSON.stringify(encoded));

 const actual=buildValidated(described,options);
 if(actual.status!=="validated")throw Error(JSON.stringify(actual));
 if(actual.value!=="1843"||enumerate(actual.image,null,framed).successes!==1843)
   throw Error("validated image failed original execution oracle");
 const preserved=structuredClone(manufactureWorld);
 const outcomes=preserved.modules.robot.paint.cases[0].outcomes;
 const split=outcomes.shift();
 outcomes.push({...split,mass:"9"},{...split,mass:"10"});
 if(validateEmitted({...described,worldDescription:preserved},actual.image,options).value!=="1843")
   throw Error("mass-preserving split changed the validated score");
 const premature=structuredClone(actual.image);premature.rows[premature.start]={done:true};
 for(const [input,picture] of [[changed,actual.image],[described,premature]])
   if(validateEmitted(input,picture,options).status!=="validator-rejected")throw Error("validator accepted a live mutation");
 // Check the original partial world, not the JS elaborator's completed copy.
 const partial=buildValidated(partialInput,options);
 if(partial.status!=="validated"||partial.value!=="1843"||
   JSON.stringify(partial.image)!==JSON.stringify(actual.image)||
   enumerate(partial.image,null,framed).successes!==1843)
   throw Error("original partial source did not cross the independent acceptance boundary");
 const omitted=structuredClone(implicit);delete omitted.sameCells;
 const redirected=structuredClone(implicit);redirected.sameCells[0][1]=["robot","painted"];
 for(const [worldDescription,reason] of [[omitted,"indexed"],[unanchored,"unresolved same-cell"],
   [conflicting,"conflicting same-cell"],[redirected,"threshold"]]){
   const result=validateEmitted({...described,worldDescription},partial.image,options);
   if(result.status!=="validator-rejected"||!result.reason.includes(reason))
     throw Error("incorrect validation of changed original wiring: "+JSON.stringify(result));
 }
 const cutRejected=validateEmitted(cut,actual.image,options);
 const observedInvariant=buildValidated(preservedCut,options);
 if(cutRejected.status!=="validator-rejected"||!cutRejected.reason.includes("cutInvariant")||
   observedInvariant.status!=="validated"||observedInvariant.value!=="1843")
   throw Error("independent validation did not check the authored cut restriction");
 const tooLarge=validateEmitted(small,room.image,options);
 const compactOK=buildValidated(small,options);
 const padding=structuredClone(compact.image);padding.rows.push({done:true});
 const padNo=validateEmitted(small,padding,options);
 if(tooLarge.status!=="validator-rejected"||!tooLarge.reason.includes("targetStorageExceeded")||
   padNo.status!=="validator-rejected"||!padNo.reason.includes("targetStorageExceeded")||
   compactOK.status!=="validated"||compactOK.value!=="1330"||
   enumerate(compactOK.image,null,framed).successes!==1330)
   throw Error("independent gate ignored the resident row budget");
 const jointOK=buildValidated(coupled,options), lowerOK=buildValidated(lowerJoint,options);
 const brokenJoint=validateEmitted(separated,sharedImage.image,options);
 const noDrawLaw=validateEmitted(unboundDraw,sharedImage.image,options);
 if(jointOK.status!=="validated"||jointOK.value!=="3800"||lowerOK.status!=="validated"||lowerOK.value!=="3743"||
   brokenJoint.status!=="validator-rejected"||!brokenJoint.reason.includes("threshold")||
   noDrawLaw.status!=="validator-rejected"||!noDrawLaw.reason.includes("draw"))
   throw Error("independent check did not bind the common draw from the original model");
 const routeKnown=buildValidated(lowShipping,options), routeDisabled=buildValidated(lowDisabled,options);
 const usedUnknown=validateEmitted(lowShipping,actual.image,options);
 const noKnownHigh=buildValidated(unknownShipping,options);
 if(routeKnown.status!=="validated"||routeKnown.value!=="570"||!flags(routeKnown.deferred)||
   noKnownHigh.compilerStatus!=="unresolved"||!flags(noKnownHigh.holes)||routeDisabled.status!=="validated"||
   routeDisabled.value!=="570"||usedUnknown.status!=="validator-rejected"||!usedUnknown.reason.includes("missingWorld"))
   throw Error("independent checker filled an open world case or refused a known execution");
 const certifiedSure=buildValidated(sureCoupled,options);
 const certifiedOuter=buildValidated(asSupport(coupled,"outer"),options);
 const failedSure=validateEmitted(sureSeparated,sure.image,options);
 const requestedScore=validateEmitted(noScores,sure.image,options);
 if(certifiedSure.status!=="validated"||certifiedSure.guarantee!=="all-admitted-executions"||
   certifiedSure.interpretation!=="exact"||Object.hasOwn(certifiedSure,"value")||!directSure(false,certifiedSure.image)||
   certifiedOuter.status!=="validated"||certifiedOuter.guarantee!=="all-admitted-executions"||certifiedOuter.interpretation!=="outer"||
   failedSure.status!=="validator-rejected"||!failedSure.reason.includes("notAccepted")||
   requestedScore.status!=="validator-rejected"||!requestedScore.reason.includes("support has no weighted score"))
   throw Error("native acceptance did not distinguish sure support from weighted objectives");
 const typedMismatch=structuredClone(described);
 typedMismatch.worldDescription.sorts.quantity=[0,1];
 typedMismatch.worldDescription.cells.audit="quantity";
 for(const a of typedMismatch.initial)a.x.audit=true;
 typedMismatch.specification.score[1].push(["field","audit","bool"]);
 const wrongDomain=validateEmitted(typedMismatch,actual.image,options);
 if(wrongDomain.status!=="validator-rejected"||!wrongDomain.reason.includes("undeclared Boolean field"))
   throw Error("independent parser hid a conflicting sort on a cell used only by the specification");
 const reordered=structuredClone(described);
 [reordered.specification.procedure.terms[0],reordered.specification.procedure.terms[1]]=
   [reordered.specification.procedure.terms[1],reordered.specification.procedure.terms[0]];
 const wrongOrder=validateEmitted(reordered,actual.image,options);
 if(wrongOrder.status!=="validator-rejected"||!wrongOrder.reason.includes("wrongCommand"))
   throw Error("validator ignored the original authored procedure");
 const wrongBinding=structuredClone(described);
 const ship=wrongBinding.target.ports.find(p=>p.op==="ship"), reject=wrongBinding.target.ports.find(p=>p.op==="reject");
 [ship.address,reject.address]=[reject.address,ship.address];
 const wrongReturn=structuredClone(described);
 for(const row of wrongReturn.target.delivered.inspect)row.report=row.report==="bad"?"ok":"bad";
 for(const revised of [wrongBinding,wrongReturn]){
   const decision=validateEmitted(revised,actual.image,options);
   if(decision.status!=="validator-rejected"||!decision.reason.includes("threshold"))
     throw Error("validator ignored the declared target meaning");
 }
 const wired=structuredClone(described);
 wired.worldDescription.bind.inspection.indexed="painted";
 const reweighted=structuredClone(described);
 reweighted.initial[1].w=1000n;
 for(const revised of [wired,reweighted]){
   const decision=validateEmitted(revised,actual.image,options);
   if(decision.status!=="validator-rejected"||!decision.reason.includes("threshold"))
     throw Error("validator ignored a live world or initial-population change");
 }

 const general=structuredClone(described);
 const world=general.worldDescription;
 world.sorts.surface=["clear","marked","unassessed"];
 world.sorts.notification=[0,1,2];
 world.cells.blemish="surface";
 world.cells.notified="notification";
 world.modules.robot.paint.write.blemish="surface";
 for(const row of world.modules.robot.paint.cases.flatMap(k=>k.outcomes))
   if(Object.hasOwn(row.patch,"blemish"))row.patch.blemish="clear";
 world.modules.inspection.read.read.indexed="surface";
 for(const row of world.modules.inspection.read.cases)row.when.indexed=row.when.indexed?"marked":"clear";
 world.modules.inspection.read.cases.push({when:{indexed:"unassessed"},outcomes:[{mass:"10",patch:{},label:"bad"}]});
 const notify=world.modules.dispatch.notify;
 notify.write.notification="notification";
 for(const row of notify.cases.flatMap(k=>k.outcomes))if(Object.hasOwn(row.patch,"notification"))row.patch.notification=1;
 for(const a of general.initial){a.x.blemish=a.x.blemish?"marked":"clear";a.x.notified=0;}
 const observed=["le",1,["field","notified","int"]];
 general.specification.accept=["eq",["field","processed","bool"],observed];
 general.specification.score[1][3]=observed;
 const generalized=buildValidated(general,options);
 if(generalized.status!=="validated"||generalized.value!=="1843"||enumerate(generalized.image,null,framed).successes!==1843)
   throw Error("declared scalar domains or nested typed assertions failed to transfer");
 const outside=structuredClone(general);outside.initial[0].x.notified=7;
 if(validateEmitted(outside,generalized.image,options).status!=="validator-rejected")
   throw Error("initial atom outside the declared finite domain passed");
 const violated=structuredClone(general);violated.specification.accept=["not",general.specification.accept];
 const negative=validateEmitted(violated,generalized.image,options);
 if(negative.status!=="validator-rejected"||!negative.reason.includes("notAccepted"))
   throw Error("a new source predicate did not constrain the fixed image");

 // Observe the same pre-paint item, in parallel with the paint command.
 // This module is silent on the wire; only the plant inspection reports.
 const composed=structuredClone(described);
 const law=composed.worldDescription;
 Object.assign(law.cells,{remembered:"flag",recorded:"flag"});
 law.modules.snapshot={remember:{read:{item:"flag"},write:{remembered:"flag",recorded:"flag"},scale:"2",
   cases:[false,true].map(item=>({when:{item},outcomes:[
     {mass:"1",patch:{remembered:item,recorded:true},label:"snapshot-only"},
     {mass:"1",patch:{},label:"ack"}
   ]}))}};
 law.bind.snapshot={item:"blemish",remembered:"remembered",recorded:"recorded"};
 law.sync.paint.with.push(["snapshot","remember"]);law.sync.paint.joint="product";law.sync.paint.report="robot";
 for(const atom of composed.initial){atom.w*=2n;Object.assign(atom.x,{remembered:false,recorded:false});}
 const bit=name=>["field",name,"bool"];
 composed.specification.accept=["or",["not",bit("recorded")],["eq",bit("remembered"),bit("flaw")]];
 composed.specification.score[1].push(bit("recorded"));
 const joint=buildValidated(composed,options);
 let wrongAfter=0;
 if(joint.status!=="validated"||joint.value!=="1843"||
   enumerate(joint.image,null,framed,({flaw,before,after})=>{
     if(before!==flaw)throw Error("wrong reference pre-state");
     if(after!==flaw)wrongAfter++;
   }).successes!==1843||wrongAfter===0)
   throw Error("synchronous snapshot did not preserve the source-level pre-state");
 const noProduct=structuredClone(composed);delete noProduct.worldDescription.sync.paint.joint;
 const alias=structuredClone(composed);alias.worldDescription.bind.snapshot.remembered="painted";
 const wrongCell=structuredClone(composed);wrongCell.worldDescription.bind.snapshot.item="painted";
 const reportSwap=structuredClone(composed);reportSwap.worldDescription.sync.paint.report="snapshot";
 for(const [input,reason] of [[noProduct,"joint product law"],[alias,"conflicting writes"],[wrongCell,"notAccepted"],[reportSwap,"missingReport"]]){
   const checked=validateEmitted(input,joint.image,options);
   if(checked.status!=="validator-rejected"||!checked.reason.includes(reason))
     throw Error("bad synchronous declaration passed: "+reason);
 }
 if(buildValidated(described,{lean:"/nonexistent/semantic-synthesis-validator"}).status!=="validator-unavailable")
   throw Error("build silently bypassed the independent validator");
 console.log(JSON.stringify({independentlyValidated:true,score:actual.value}));
}

if(process.argv.includes("--deterministic-law")){
 const {elaborateWorldTables}=await import("./world-tables.mjs");
 const {lawCases}=await import("./finite-law.mjs");
 const expressed=revise(), law={read:{flaw:"flag",processed:"flag"},parameters:{defective:"flag"},
   write:{processed:"flag"},report:"ack",patch:{processed:{
     when:["if",["read","processed"],false,["eq",["read","flaw"],["parameter","defective"]]],value:true
   }}};
 expressed.deterministicLaws={disposition:law};
 for(const [op,defective] of [["ship",false],["reject",true]]){
   const {read,write}=expressed.modules.robot[op];
   expressed.modules.robot[op]={read,write,law:{name:"disposition",arguments:{defective}}};
   const flag=new Map([["flag",{base:"bool",values:[false,true],has:v=>typeof v==="boolean"}]]);
   const derived=lawCases(law,read,write,{defective},flag,"weighted");
   for(const row of derived.cases){
     const old=manufactureWorld.modules.robot[op].cases.find(x=>x.when.flaw===row.when.flaw&&x.when.processed===row.when.processed);
     const [before]=old.outcomes,[after]=row.outcomes;
     if(JSON.stringify(before.patch)!==JSON.stringify(after.patch)||before.label!==after.label||before.mass!==after.mass)
       throw Error("a no-write case was altered during expression elaboration");
   }
 }
 const loadable=JSON.parse(JSON.stringify(expressed));
 const old=elaborateWorldTables(manufactureWorld), lowered=elaborateWorldTables(loadable);
 if(lowered.status!=="checked")throw Error(JSON.stringify(lowered));
 for(const flaw of [false,true])for(const processed of [false,true])for(const op of ["ship","reject"]){
   const z={g:0,w:1n,x:{flaw,processed}};
   if(JSON.stringify(old.world.ops[op](z),(_,x)=>typeof x==="bigint"?String(x):x)!==
      JSON.stringify(lowered.world.ops[op](z),(_,x)=>typeof x==="bigint"?String(x):x))
     throw Error("deterministic write differs from supplied table");
 }
 const input={...described,worldDescription:loadable}, candidate=buildChecked(input);
 if(candidate.status!=="emitted"||checkInstalled(input,candidate).status!=="verified-relative-to-premises"||
    candidate.claimed[0]!=="1843"||enumerate(candidate.image,null,framed).successes!==1843)
   throw Error("compiled term world failed the existing source or independent replay");
 const changed=structuredClone(expressed);changed.modules.robot.ship.law.arguments.defective=true;
 const revised={...input,worldDescription:changed};
 if(buildChecked(revised).status!=="unrealizable-within-source"||checkInstalled(revised,candidate).status!=="stale-premises")
   throw Error("deterministic world edit did not change achievable source");
 const missing=structuredClone(expressed);delete missing.modules.robot.ship.law.arguments.defective;
 const open=buildChecked({...input,worldDescription:missing});
 if(open.status!=="unresolved"||!open.holes.some(h=>h.sort==="deterministic law parameter"&&h.name==="defective"))
   throw Error("the missing literal parameter became an authorized control choice");
 const malformed=structuredClone(expressed);malformed.deterministicLaws.disposition.patch.processed.value=10;
 if(buildChecked({...input,worldDescription:malformed}).status!=="invalid-world")
   throw Error("wrong patch expression type was accepted");
 console.log(JSON.stringify({deterministicDisposition:{oneLawTwoOperations:true,matchedScore:1843,changedLaw:"unrealizable",absentArgument:"unresolved"}}));
}
