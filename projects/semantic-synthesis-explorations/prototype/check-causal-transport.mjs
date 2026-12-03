import assert from "node:assert/strict";
import {buildChecked,buildCausalTransport,checkCausalTransport,checkInstalled,enumerateCheckedCandidates} from "./verify-installed.mjs";
import {installCausalTransport} from "./installed-stream.mjs";

// Interface conformance only: a parameterized pair of scalar-effect
// alphabets. The source reveals a Boolean law, the native target may
// rename, swap, merge or delay that observation. Truth remains a
// proof-side coordinate, and the solver must use only actual reports.
function input({near=false,read="rename",splice=false,alias=false}={}){
 const [ask,a,b]=near?["native-sample","native-low","native-high"]:["sample","low","high"];
 const observe={read:{},write:{bit:"B"},
   cases:[{when:{},outcomes:[{label:"z",patch:{bit:false}},{label:"o",patch:{bit:true}}]}]};
 const settle=bit=>({read:{bit:"B"},write:{out:"B"},
   cases:[false,true].map(x=>({when:{bit:x},outcomes:[{label:"t",patch:{out:splice?!x:x}}]}))});
 const M={sample:observe,low:settle(false),high:settle(true)};
 const sync=Object.fromEntries([[ask,"sample"],[a,"low"],[b,"high"]].map(([k,v])=>[k,{with:[["M",v]],report:"M"}]));
 const report0=near?(read==="merge"?"events":read==="swap"?"R1":"R0"):"old0";
 const report1=near?(read==="merge"?"events":read==="swap"?"R0":"R1"):"old1";
 const ports=Object.keys(sync), action=op=>({op:"act",name:op}), after={op:"choose",names:[a,b]};
 const procedure=near?{op:"seq",terms:[action(ask),after]}:{op:"receive",command:ask,cases:[
   {report:[report0],then:action(a)},{report:[report1],then:action(b)}
 ]};
 const target={ports:ports.map((op,i)=>({kind:"command",op,address:(near?"machine:":"reference:")+(alias?i%2:i)})),
   delivered:{[ask]:[{raw:"z",report:report0,delay:read==="late"?1:0},
   {raw:"o",report:report1,delay:read==="late"?1:0}], [a]:[{raw:"t",report:"end",delay:0}],
   [b]:[{raw:"t",report:"end",delay:0}]}};
 return {semantics:"support",interpretation:"exact",
   worldDescription:{semantics:"support",sorts:{B:[false,true]},cells:{bit:"B",out:"B"},
    bind:{M:{bit:"bit",out:"out"}},modules:{M},sync},
   specification:{procedure,accept:true,score:0,floors:["0"]},target,
   initial:[{x:{bit:false,out:false},g:0,w:1n}],premises:{initial:"init",mission:"source",
   ...Object.fromEntries(ports.flatMap(k=>[["world:"+k,k],["target:"+k,k]]))}};
}
const comparison={fields:[["bit","bit"],["out","out"]],
 commands:{"native-sample":"sample","native-low":"low","native-high":"high"},
 referenceReports:{old0:null,old1:null,end:"finished"},
 nativeReports:{R0:null,R1:null,events:null,end:"finished"}};
const old=input(),artifact=buildChecked(old);
assert.equal(artifact.status,"emitted",JSON.stringify(artifact));
for(const read of ["rename","swap","merge","late"]){
 const revised=input({near:true,read}), available=enumerateCheckedCandidates(revised);
 assert.equal(available.status,"enumerated");assert.ok(available.images.length>0);
 const passing=available.images.filter(a=>checkCausalTransport(old,artifact,revised,a,comparison).status==="verified-causal-transport");
 const result=buildCausalTransport(old,artifact,revised,comparison);
 assert.equal(result.status==="emitted-causal-transport",passing.length>0);
 if(read==="merge"||read==="late"){
   assert.equal(passing.length,0);assert.equal(result.status,"causal-transport-not-built");continue;
 }
 assert.equal(passing.length,1);
 assert.equal(checkInstalled(revised,result.artifact).status,"verified-relative-to-premises");
 for(const y of ["R0","R1"]){
   const sim=installCausalTransport(old,artifact,revised,result.artifact,comparison);
   assert.equal(sim.status,"ready");assert.equal(sim.current().address,"machine:0");
   assert.equal(sim.receive([y]).address,"machine:"+((y==="R0")===(read==="rename")?1:2));
   assert.equal(sim.receive(["end"]).status,"done");
 }
 const wrong=available.images.find(a=>checkCausalTransport(old,artifact,revised,a,comparison).status!=="verified-causal-transport");
 assert.equal(checkInstalled(revised,wrong).status,"verified-relative-to-premises");
 assert.equal(installCausalTransport(old,artifact,revised,wrong,comparison).status,"causal-prefix-comparison-failed");
}
const spliced=input({near:true,splice:true});
assert.equal(buildChecked(spliced).status,"emitted");
assert.equal(buildCausalTransport(old,artifact,spliced,comparison).status,"causal-transport-not-built");
const renamed=input({near:true});
const thin=structuredClone(comparison);
thin.fields=thin.fields.slice(0,1);
assert.equal(buildCausalTransport(old,artifact,spliced,thin).status,"emitted-causal-transport");
const undeclared=structuredClone(comparison);
delete undeclared.nativeReports.R0;
assert.equal(buildCausalTransport(old,artifact,renamed,undeclared).status,"causal-transport-unresolved");
assert.notEqual(buildCausalTransport(old,artifact,input({near:true,alias:true}),comparison).status,"emitted-causal-transport");
console.log("causal transport projection, information, original-path acceptance and native dispatch conformance passed");
