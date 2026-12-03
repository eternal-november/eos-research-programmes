import assert from "node:assert/strict";
import {buildChecked,checkInstalled,checkProposedImage} from "./verify-installed.mjs";
import {installStream} from "./installed-stream.mjs";
import {rational,show} from "./rational.mjs";

// Structural conformance over symbolic Boolean fields. In the repeated law
// each trial retries with probability j/d; the worst successful return
// mass is 1/d. Both native nodes have the same two lawful lottery choices.
function input(d,j,violation=false){
 const kernel=(good,retry)=>({read:{},write:{win:"B",bad:"B"},scale:String(d),
   cases:[{when:{},outcomes:[
     {label:"yes",patch:{win:true,bad:false},mass:String(good)},
     {label:"no",patch:{win:false,bad:false},mass:String(d-good-retry)},
     {label:"again",patch:{win:false,bad:violation},mass:String(retry)}
   ]}]});
 const M={low:kernel(1,j),high:kernel(d-j-1,j),plain:kernel(1,0)};
 const plant={semantics:"weighted",sorts:{B:[false,true]},cells:{win:"B",bad:"B"},
   modules:{M},bind:{M:{win:"win",bad:"bad"}},
   sync:Object.fromEntries(Object.keys(M).map(n=>[n,{with:[["M",n]],report:"M"}]))};
 const menus={first:["low","high"],second:["low","high"],plain:["plain"]};
 const node=(primitive,repeat)=>({primitive,on:{
   yes:{return:"completed"},no:{return:"completed"},...(repeat?{again:{go:repeat}}:{})
 }});
 const calls={r:{entry:"a",nodes:{a:node("first","b"),b:node("second","a")}},
   s:{entry:"p",nodes:{p:node("plain")}}};
 const names=Object.keys(calls),specification={procedure:{op:"choose",names},
   accept:true,score:["indicator",["field","win","bool"]],floors:["0"],
   duringRunner:["not",["field","bad","bool"]]};
 return {semantics:"weighted",interpretation:"exact",
   worldDescription:{kind:"stochastic-authority",authority:"full-state-after-command",plant,menus,
     runner:{return:"almost-sure",ports:{first:"low:0",second:"low:1",plain:"low:2"},calls}},
   specification,target:{ports:names.map(op=>({kind:"command",op,address:"upper:"+op})),
     delivered:Object.fromEntries(names.map(op=>[op,[{raw:"completed",report:"observed",delay:0}]]))},
   initial:[{x:{win:false,bad:false},g:0,w:1n}],
   premises:{initial:"init",mission:"source",...Object.fromEntries(names.flatMap(op=>[["world:"+op,op],["target:"+op,op]]))}};
}
const proposed=op=>({start:0,rows:[{port:"upper:"+op,exits:{'["observed"]':1}},{done:true}]});
for(let d=5;d<=9;d++)for(let j=1;j<=d-3;j++){
 const raw=input(d,j);
 const r=checkProposedImage(raw,proposed("r")), s=checkProposedImage(raw,proposed("s"));
 assert.equal(r.status,"emitted",JSON.stringify(r)); assert.equal(s.status,"emitted",JSON.stringify(s));
 assert.deepEqual(r.claimed,[show(rational(1n,BigInt(d-j)))]);
 assert.deepEqual(s.claimed,[show(rational(1n,BigInt(d)))]);
 assert.equal(checkInstalled(raw,r).status,"verified-relative-to-premises");
 assert.equal(checkInstalled(raw,{...r,claimed:[String(d)]}).status,"incorrect-claim");
 const source=structuredClone(raw);
 source.initial[0].w=BigInt(d-j);source.specification.floors=["1"];
 const compiled=buildChecked(source);
 assert.equal(compiled.status,"emitted",JSON.stringify(compiled));
 assert.equal(compiled.image.rows[0].port,"upper:r");
 assert.equal(checkInstalled(source,compiled).status,"verified-relative-to-premises");
 assert.deepEqual(compiled.claimed,["1"]);
 const driver=installStream(source,compiled);
 assert.deepEqual(driver.current(),{status:"command",address:"low:0",step:0,lowerStep:0});
 for(let k=1;k<=2*d;k++)
   assert.deepEqual(driver.receiveLower("again"),{status:"command",address:"low:"+(k%2),step:0,lowerStep:k});
 assert.deepEqual(driver.receiveLower("no"),{status:"done",steps:1});
 const fake=installStream(source,compiled);
 assert.equal(fake.receiveLower("completed").status,"outside-runner-contract");
 const unsure=structuredClone(source);unsure.worldDescription.runner.return="sure";
 assert.notEqual(buildChecked(unsure).status,"emitted");
 const unsafe=input(d,j,true);
 assert.notEqual(checkProposedImage(unsafe,proposed("r")).status,"emitted");
 delete unsafe.specification.duringRunner;
 assert.equal(checkProposedImage(unsafe,proposed("r")).status,"emitted");
 // The second lower command now has a different law. A retry from the
 // first row reaches it once, so the lower score is 1/d + j/d * (1/d).
 const asymmetric=structuredClone(raw);
 asymmetric.worldDescription.menus.second=["plain"];
 const alternative=checkProposedImage(asymmetric,proposed("r"));
 assert.equal(alternative.status,"emitted");
 assert.deepEqual(alternative.claimed,[show(rational(BigInt(d+j),BigInt(d*d)))]);
 assert.equal(checkInstalled(asymmetric,alternative).status,"verified-relative-to-premises");
 const mislabeled=structuredClone(raw);delete mislabeled.worldDescription.runner.calls.r.nodes.b.on.no;
 assert.notEqual(checkProposedImage(mislabeled,proposed("r")).status,"emitted");
}
console.log("sealed runner compilation, exact continuation, acceptance and native dispatch conformance passed");


// The portable protocol consumes *lower reply letters*, not upper returns.
{
 const {mkdtempSync,writeFileSync,rmSync}=await import("node:fs");
 const {tmpdir}=await import("node:os");
 const {join}=await import("node:path");
 const {fileURLToPath}=await import("node:url");
 const {spawnSync}=await import("node:child_process");
 const dir=mkdtempSync(join(tmpdir(),"ss-runner-portable-"));
 try{
   const raw=input(7,2);raw.initial[0].w=5n;raw.specification.floors=["1"];
   const {premises,...source}=raw, job=join(dir,"job.json"), artifact=join(dir,"image.json");
   writeFileSync(job,JSON.stringify(source,(_,v)=>typeof v==="bigint"?String(v):v));
   const main=fileURLToPath(new URL("./portable.mjs",import.meta.url));
   const invoke=(args,input)=>spawnSync(process.execPath,[main,...args],{input,encoding:"utf8"});
   const compilation=invoke(["compile",job]);
   assert.equal(compilation.status,0,compilation.stdout);writeFileSync(artifact,compilation.stdout);
   const verification=invoke(["check",job,artifact]);assert.equal(verification.status,0,verification.stdout);
   const execution=invoke(["run",job,artifact],'{"reply":"again"}\n{"reply":"again"}\n{"reply":"yes"}\n');
   assert.equal(execution.status,0,execution.stdout);
   assert.deepEqual(execution.stdout.trim().split("\n").map(JSON.parse),[
     {status:"command",address:"low:0",step:0,lowerStep:0},
     {status:"command",address:"low:1",step:0,lowerStep:1},
     {status:"command",address:"low:0",step:0,lowerStep:2},
     {status:"done",steps:1}]);
   const bypass=invoke(["run",job,artifact],'{"delivered":["observed"]}\n');
   assert.equal(bypass.status,1);
   assert.equal(JSON.parse(bypass.stdout.trim().split("\n").at(-1)).status,"invalid-lower-report");
 }finally{rmSync(dir,{recursive:true,force:true});}
}
