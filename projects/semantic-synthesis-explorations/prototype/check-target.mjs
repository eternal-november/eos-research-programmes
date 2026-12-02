import {buildChecked,checkInstalled} from "./verify-installed.mjs";
import {compileForTarget} from "./target.mjs";
import {codes, request, enumerate} from "./buridan.mjs";
import {batteryFixture,parameters,runODE} from "./battery.mjs";
const directReport=(raw,delay)=>({raw,report:raw,delay});
const interfaces=delay=>Object.fromEntries(Object.keys(codes).map(op=>[op,op==="inspect"?
 [directReport("bad",delay),directReport("ok",delay)]:[{raw:"ack",report:null,delay:0}]]));
const plant=request("inspect","paint",1300n);
const onTarget=(spec,delivered)=>compileForTarget({...spec,target:{...spec.target,delivered}});
const immediate=onTarget(plant,interfaces(0)), delayed=onTarget(plant,interfaces(2));
const high=onTarget({...plant,doctrine:{...plant.doctrine,floors:[1601n]}},interfaces(2));
const unknown=interfaces(0);delete unknown.inspect;
const open=onTarget(plant,unknown);
if(immediate.status!=="emitted"||delayed.status!=="emitted"||high.status!=="unrealizable-within-source"||open.status!=="unresolved"||open.holes[0].requires.operation!=="inspect")throw Error("target declarations did not reach synthesis");
// Independent runtime delivery: same plant, addresses and outcomes; at the
// command boundary at which inspection is delivered send it exactly once.
function native(delay){
 let report;
 return (step,raw)=>{
   if(step===0)report=raw;
   return JSON.stringify(step===delay?[report]:[]);
 };
}
const a=enumerate(immediate.program,null,native(0)), b=enumerate(delayed.program,null,native(2));
const stale=enumerate(immediate.program,null,native(2));
if(a.successes!==1843||b.successes!==1330||stale.status!=="outside-contract")throw Error("target runtime replay");
const shipCounts=Object.fromEntries(Object.entries(b.traces).map(([trace,n])=>[trace,n]));
if(Object.keys(shipCounts).some(t=>!t.startsWith("ipsn")))throw Error("unexpected late-target disposition");
console.log(JSON.stringify({immediate:a.successes,late:b.successes,lateHigh:high.status,unbound:open.holes,wrongTarget:stale.status}));

const facts=Object.fromEntries(["initial","mission",...Object.keys(codes).map(x=>"world:"+x),...Object.keys(codes).map(x=>"target:"+x)].map(x=>[x,"bench/"+x+"/1"]));
const specified={...plant,premises:facts,target:{...plant.target,delivered:interfaces(0)}};
const built=buildChecked(specified);
const clean=checkInstalled(specified,built);
if(clean.status!=="verified-relative-to-premises"||clean.value[0]!=="1843")throw Error("receipt verifier");
const changed=checkInstalled({...specified,target:{...specified.target,delivered:interfaces(2)}},built);
const missing=checkInstalled({...specified,premises:{...facts,"world:paint":null}},built);
const alteredFact=checkInstalled({...specified,premises:{...facts,"world:paint":"bench/world:paint/2"}},built);
const falsifiedClaim=checkInstalled(specified,{...built,claimed:["2000"]});
const mutated=structuredClone(built);
const bad=mutated.image.rows[mutated.image.start].exits['["bad"]'];
const faced=mutated.image.rows[bad].exits["[]"];
if(mutated.image.rows[faced].port!=="r")throw Error("unmatched mutation");
mutated.image.rows[faced].port="s"; // still a legal command; breaks quantitative evidence at higher floor
const flipped=checkInstalled(specified,mutated);
const physicalEval=enumerate(mutated.image,null,native(0));
if(changed.status!=="stale-premises"||missing.status!=="unresolved"||alteredFact.status!=="stale-premises"||falsifiedClaim.status!=="incorrect-claim"||
   flipped.status!=="incorrect-claim"||physicalEval.successes!==1330||flipped.actual[0]!=="1330")throw Error("decisive seam");
const sharper={...specified,doctrine:{...specified.doctrine,floors:[1601n]}};
const newer=buildChecked(sharper);newer.image=mutated.image;
if(checkInstalled(sharper,newer).status!=="threshold-failed")throw Error("missed bound");
console.log(JSON.stringify({clean,changed,missing,alteredFact,falsifiedClaim,flipped}));



function verifyBattery(load){
 const input=batteryFixture(load);
 const ops=input.target.ports.map(p=>p.op);
 const keys=["initial","mission",...ops.map(op=>"world:"+op),...ops.map(op=>"target:"+op)];
 const facts=Object.fromEntries(keys.map(key=>[key,"fixture/supply/"+load+"/"+key+"/1"]));
 const rules=lag=>Object.fromEntries(ops.map(op=>[op,/^strong|^weak/.test(op)?
     ["low","high"].map(raw=>({raw,report:raw,delay:lag})):
     [{raw:"null",report:null,delay:0}]]));
 const cfg={...input,premises:facts,target:{...input.target,delivered:rules(0)}};
 const artifact=buildChecked(cfg), check=checkInstalled(cfg,artifact);
 if(artifact.status!=="emitted"||check.status!=="verified-relative-to-premises")throw Error("support receipt check");
 const variant=structuredClone(artifact);
 const firstSvc=variant.image.rows.find(q=>q.port?.startsWith("power:serve"));if(!firstSvc)throw Error("mission bypass");
 firstSvc.port=firstSvc.port==="power:serveA"?"power:serveB":"power:serveA";
 const changed=checkInstalled(cfg,variant);
 if(changed.status!=="invalid-image")throw Error("malformed robust program accepted");
 const delayed=buildChecked({...cfg,target:{...cfg.target,delivered:rules(2)}});
 if(delayed.status!=="uncertified")throw Error("outer model return status overstated");
 let count=0, invalidTraj=0;
 for(const h of [0,1])for(const a of parameters(h===0))for(const b of parameters(h===1))for(const noise of [-.11,.11]){
  const decode=raw=>JSON.stringify(raw===null?[]:[raw]);
  if(!runODE(artifact.image,load,[a,b],noise,decode).ok)throw Error("model replay");
  const counter=runODE(variant.image,load,[a,b],noise,decode);
  if(!counter.ok&&counter.svc<3.15)invalidTraj++;
  count++;
 }
 if(!invalidTraj)throw Error("no independent plant witness for corrupted image");
 return {load,count,invalidTraj,certified:check.status,delayed:delayed.status};
}
console.log(JSON.stringify({support:[0,.9,1.9].map(verifyBattery)}));

const missingLabel=interfaces(0);
missingLabel.inspect=missingLabel.inspect.filter(x=>x.raw!=="ok");
const partial=onTarget(plant,missingLabel);
if(partial.status!=="unresolved"||partial.holes[0].requires.raw!=="ok")throw Error("reachable missing event did not residualize");

const earlyStop=structuredClone(built);
earlyStop.image.rows[earlyStop.image.start].done=true;
if(checkInstalled(specified,earlyStop).status!=="invalid-image"||
   enumerate(earlyStop.image,null,native(0)).status!=="outside-contract")
 throw Error("accepted false terminal in weighted image");
const supply=batteryFixture(1.9), ops=supply.target.ports.map(p=>p.op);
const facts2=Object.fromEntries(["initial","mission",...ops.flatMap(op=>["world:"+op,"target:"+op])].map(k=>[k,"supply-model/"+k]));
const wired={...supply,premises:facts2,target:{...supply.target,delivered:Object.fromEntries(ops.map(op=>[op,/^(strong|weak)/.test(op)?["low","high"].map(raw=>({raw,report:raw,delay:0})):[{raw:"null",report:null,delay:0}]]))}};
const earlyBattery=buildChecked(wired);
earlyBattery.image.rows[earlyBattery.image.start].done=true;
const packs=[{alpha:.5,E:3.6,R1:.12,R0:.25},{alpha:.5,E:3.6,R1:.12,R0:.1}];
const idleReplay=runODE(earlyBattery.image,1.9,packs,0);
if(checkInstalled(wired,earlyBattery).status!=="invalid-image"||idleReplay.ok||idleReplay.trace.length)throw Error("empty execution counted as service");
const firstBg=supply.world.ops.bg(supply.initial[1])[0][1];
if(supply.world.ops.bg(firstBg)!=null)throw Error("background voltage checked on wrong pack");
const repeat={start:0,rows:[{port:"power:bg",exits:{null:1}},{port:"power:bg",exits:{null:2}},{done:true}]};
const unsafeBg=runODE(repeat,1.9,packs,0);
if(unsafeBg.ok||unsafeBg.trace.length!==2||Math.abs(unsafeBg.diag-2.954)>1e-6)throw Error("missing voltage violation");
console.log(JSON.stringify({falseTerminal:"rejected in both interpretations",secondBackgroundVoltage:unsafeBg.diag}));
