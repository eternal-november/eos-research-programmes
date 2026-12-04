import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {mkdtempSync,writeFileSync,rmSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {fileURLToPath} from "node:url";
import {spawnSync} from "node:child_process";
import {compileObservationDesign as compile,checkObservationDesign as check,installObservationDesign as install,
 diagnoseObservationDesign as diagnose,compareObservationDesignPrefixes as compare} from "./observation-design.mjs";
const clone=structuredClone,hash=x=>createHash("sha256").update(JSON.stringify(x)).digest("hex");
const flag=n=>["field",n,"bool"];

// Structural independent bits. Only the bit tested by take:k controls
// the authored requirement. Two sufficient routes carry different extra
// causal information; the late route carries the truthful critical bit
// too, but only at completion of the command it would have informed.
function family(extra=0){
 const D=[0,1],T=D.flatMap(bit=>D.flatMap(p=>D.map(q=>({bit,p,q}))));
 const M={emit:{read:{bit:"D",p:"D",q:"D"},write:{},cases:T.map(when=>({when,outcomes:[
   {label:["emit",when.bit,when.p,when.q].join(":"),patch:{}}]}))}};
 for(const k of D)M["take:"+k]={read:{bit:"D"},write:{valid:"B",used:"B"},cases:D.map(bit=>({
   when:{bit},outcomes:[{label:"done",patch:{valid:bit===k,used:true}}]}))};
 const worldDescription={semantics:"support",sorts:{D,B:[false,true]},
   cells:{bit:"D",p:"D",q:"D",valid:"B",used:"B"},modules:{M},
   bind:{M:{bit:"bit",p:"p",q:"q",valid:"valid",used:"used"}},
   sync:Object.fromEntries(Object.keys(M).map(op=>[op,{with:[["M",op]],report:"M"}]))};
 const critical=D.map(i=>"bit:"+i),pLabels=D.map(i=>"p:"+i),qLabels=D.map(i=>"q:"+i),letters=[...critical,...pLabels,...qLabels];
 const emit=T.map(({bit,p,q})=>({raw:["emit",bit,p,q].join(":"),alternatives:[[
   {actor:"sender",report:"bit:"+bit,delay:0},{actor:"sender",report:"p:"+p,delay:0},
   {actor:"sender",report:"q:"+q,delay:0}
 ]]}));
 const done=[{raw:"done",alternatives:[[]]}];
 const assembly={kind:"open-controller-assembly",worldDescription,
   initial:T.map(x=>({x:{...x,valid:true,used:false},delivered:[[],[]]})),
   specification:{invariant:flag("valid"),accept:flag("used"),completion:"sure"},
   target:{actors:[{id:"decide",ports:{"take:0":"d:0","take:1":"d:1"}},{id:"sender",ports:{emit:"s:emit"}}],
     protocol:{start:0,rows:[{grants:{sender:1},events:[]},{grants:{decide:2},events:[]},{grants:{},events:[]}]},
     delivery:{emit,"take:0":done,"take:1":done}}};
 const opts=D.map(k=>({command:"take:"+k,after:3}));
 const acting=i=>({final:false,issues:opts,reports:Object.fromEntries(letters.map(l=>[
   l,[l==="bit:0"?1:l==="bit:1"?2:i]
 ]))});
 const sketch={kind:"open-local-sketch/v1",actors:{
   decide:{start:0,rows:[acting(0),acting(1),acting(2),
     {final:true,issues:[{command:null,after:null}],reports:Object.fromEntries(letters.map(l=>[l,[3]]))}]},
   sender:{start:0,rows:[
     {final:false,issues:[{command:"emit",after:1}],reports:Object.fromEntries(letters.map(l=>[l,[0]]))},
     {final:true,issues:[{command:null,after:null}],reports:Object.fromEntries(letters.map(l=>[l,[1]]))}]}
 }};
 const opt=(name,wire,energy,labels=null,delay=0)=>({name,use:{wire,energy},route:labels?{to:"decide",labels,delay}:null});
 return {kind:"passive-observation-design",assembly,sketch,
   family:{contract:"passive-copy-at-completed-cuts",capacities:{wire:2,energy:2},modules:[
     {name:"inform",pickup:"sender",options:[opt("none",0,0),opt("late",0,0,critical,1),
       opt("P",1,0,[...critical,...pLabels]),opt("Q",0,1,[...critical,...qLabels])]},
     ...Array.from({length:extra},(_,i)=>({name:"aux:"+i,pickup:"sender",
       options:[opt("off",0,0),opt("extra",1,1,pLabels)]}))
   ]}};
}

const sizes=[];
for(const extra of [0,3,6]){
 const raw=family(extra),r=compile(raw);
 assert.equal(r.status,"observation-designs-certified",JSON.stringify(r));
 assert.equal(r.frontier,"exact-cost-front-for-declared-family-and-sketch");
 assert.deepEqual(r.front.map(a=>a.pick.inform).sort(),["P","Q"]);
 assert.deepEqual(r.front.map(a=>a.cost),[{energy:0,wire:1},{energy:1,wire:0}]);
 assert.equal(r.effect.status,"effect-path-possible-in-relaxation");
 assert.ok(r.stats.losses>=2);
 if(extra)assert.ok(r.stats.capacityPruned+r.stats.dominatedPruned>0);
 for(const a of r.front){
   assert.equal(check(raw,a).status,"verified-observation-design");
   for(const bit of [0,1]){
     const s=install(raw,a),kind=a.pick.inform.toLowerCase();
     s.initialize([[],[]]);assert.equal(s.begin("grant","sender").address,"s:emit");
     s.receive([["bit:"+bit,kind+":0"],["bit:"+bit,"p:0","q:0"]]);
     assert.equal(s.begin("grant","decide").address,"d:"+bit);
     assert.equal(s.receive([[],[]]).status,"done");
   }
 }
 const [p,q]=r.front;
 let reads=0;
 const snapshot={...p,get image(){return ++reads===1?p.image:null;}};
 const evidence=compare(raw,snapshot,q);assert.equal(reads,1);
 assert.equal(evidence.status,"observation-incomparability-witnessed",JSON.stringify(evidence));
 for(const {first:a,second:b} of Object.values(evidence.witnesses)){
   assert.equal(a.actor,"decide");assert.equal(a.step,1);assert.equal(a.protocolRow,b.protocolRow);
   assert.deepEqual(a.sourceHistory,b.sourceHistory);assert.notDeepEqual(a.targetHistory,b.targetHistory);
 }
 sizes.push({modules:extra+1,nodes:r.stats.nodes,planCalls:r.stats.planCalls,front:r.front.length});
}
{
 const raw=family(),r=compile(raw);
 const partial=compile(raw,{maxPlanCalls:r.stats.planCalls-1});
 assert.equal(partial.status,"observation-designs-certified");
 assert.equal(partial.frontier,"partial-cost-front-of-confirmed-designs");assert.ok(partial.truncated);
 assert.equal(partial.front.length,1);assert.equal(check(raw,partial.front[0]).status,"verified-observation-design");
 const unsupported=family();
 for(const c of unsupported.assembly.target.delivery.emit)
   for(const batch of c.alternatives)for(const msg of batch)if(msg.report==="p:0")msg.delay=1;
 unsupported.family.modules[0].options.push({name:"outside-native-delay",use:{wire:0,energy:0},
   route:{to:"decide",labels:["p:0"],delay:4096}});
 const limited=compile(unsupported);
 assert.equal(limited.status,"observation-designs-certified");
 assert.equal(limited.frontier,"partial-cost-front-of-confirmed-designs");
 assert.ok(limited.stats.unresolved>0);assert.equal(limited.front.length,2);
 const late=family();late.family.capacities={wire:0,energy:0};
 late.family.modules[0].options=late.family.modules[0].options.filter(o=>o.name!=="none");
 const t=compile(late);
 assert.equal(t.status,"no-certified-observation-design-in-family");
 assert.equal(t.effect.status,"effect-path-possible-in-relaxation");
 assert.equal(t.stats.losses,1);
 const blocked=family();blocked.assembly.target.protocol.rows[1].grants={};
 assert.equal(diagnose(blocked).status,"no-authorized-effect-path");
 assert.equal(compile(blocked).status,"observation-design-effect-obstruction");
 assert.equal(diagnose(blocked,{maxEffectStates:1}).status,"effect-diagnostic-unresolved");
 const wrong=clone(r.front[0]),mutated=clone(r.front[0]);
 wrong.pick.inform="Q";
 assert.equal(check(raw,wrong).status,"invalid-observation-design-binding");
 mutated.image.actors.decide.rows[1].command="take:1";mutated.imageDigest=hash(mutated.image);
 assert.equal(check(raw,mutated).status,"observation-design-native-refuted");
 const fake=install(raw,r.front[0]);
 fake.initialize([[],[]]);fake.begin("grant","sender");
 // Even a truthful individual label is not a licensed independent joint copy.
 assert.equal(fake.receive([["bit:1","p:0"],["bit:0","p:0","q:0"]]).status,"outside-open-assembly-contract");
}
if(process.argv.includes("--portable")){
 const dir=mkdtempSync(join(tmpdir(),"ss-design-"));
 try{
   const cli=fileURLToPath(new URL("./portable.mjs",import.meta.url)),j=join(dir,"job.json"),a=join(dir,"bundle.json");
   const doc=family();writeFileSync(j,JSON.stringify(doc));
   const call=(args,input)=>spawnSync(process.execPath,[cli,...args],{encoding:"utf8",input});
   const compiled=call(["compile",j]);assert.equal(compiled.status,0,compiled.stdout+compiled.stderr);
   writeFileSync(a,compiled.stdout);assert.equal(call(["check",j,a]).status,0);
   assert.equal(JSON.parse(call(["run",j,a],"").stdout).status,"choose-observation-design");
   const trace=[{initial:[[],[]]},{grant:"sender"},{delivered:[["bit:1","q:0"],["bit:1","p:0","q:0"]]},
     {grant:"decide"},{delivered:[[],[]]}].map(JSON.stringify).join("\n")+"\n";
   const ran=call(["run",j,a,"1"],trace);assert.equal(ran.status,0,ran.stdout+ran.stderr);
   const states=ran.stdout.trim().split("\n").map(JSON.parse);
   assert.deepEqual(states.filter(s=>s.status==="command").map(s=>s.address),["s:emit","d:1"]);
   assert.deepEqual(states.at(-1),{status:"done",steps:2});
   writeFileSync(j,JSON.stringify(doc)+"\n");
   assert.equal(JSON.parse(call(["run",j,a,"1"],trace).stdout).status,"stale-job");
 }finally{rmSync(dir,{recursive:true,force:true});}
}
process.stdout.write(JSON.stringify({status:"passive-observation-design-conformance-passed",sizes})+"\n");
