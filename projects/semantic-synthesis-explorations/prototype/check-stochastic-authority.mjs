import assert from "node:assert/strict";
import {buildChecked,checkInstalled,checkProposedImage} from "./verify-installed.mjs";
import {installStream} from "./installed-stream.mjs";

// Algebraic conformance: a one-step family has exact values
// min(1,d-1)=1, d-2, and d on a common initial mass d. The last
// command is ineligible by hard safety even though its score is high.
function input(d){
 const kernel=(yes,bad=false)=>({read:{},write:{win:"B",bad:"B"},scale:String(d),
   cases:[{when:{},outcomes:[
     {label:"ack",patch:{win:true,bad},mass:String(yes)},
     {label:"ack",patch:{win:false,bad},mass:String(d-yes)}
   ]}]});
 const world={semantics:"weighted",sorts:{B:[false,true]},cells:{win:"B",bad:"B"},
   bind:{M:{win:"win",bad:"bad"}},modules:{M:{lo:kernel(1),hi:kernel(d-1),
   protected:kernel(d-2),illicit:kernel(d,true)}}};
 world.sync=Object.fromEntries(Object.keys(world.modules.M).map(op=>[op,{with:[["M",op]],report:"M"}]));
 const menus={fragile:["lo","hi"],durable:["protected"],forbidden:["illicit"]};
 const names=Object.keys(menus);
 return {semantics:"weighted",interpretation:"exact",
   worldDescription:{kind:"stochastic-authority",authority:"full-state-after-command",plant:world,menus},
   specification:{procedure:{op:"choose",names},accept:["not",["field","bad","bool"]],
     score:["indicator",["field","win","bool"]],floors:[String(d-2)]},
   target:{ports:names.map(op=>({kind:"command",op,address:"issue:"+op})),
     delivered:Object.fromEntries(names.map(op=>[op,[{raw:"ack",report:"report",delay:0}]]))},
   initial:[{x:{win:false,bad:false},g:0,w:BigInt(d)}],
   premises:{initial:"init",mission:"source",...Object.fromEntries(names.flatMap(op=>[["world:"+op,op],["target:"+op,op]]))}};
}
function proposal(op){
 return {start:0,rows:[{port:"issue:"+op,exits:{'["report"]':1}},{done:true}]};
}
for(const d of [5,7,9,12]){
 const raw=input(d),built=buildChecked(raw);
 assert.equal(built.status,"emitted",JSON.stringify(built));
 assert.equal(built.image.rows[0].port,"issue:durable");
 assert.deepEqual(built.claimed,[String(d-2)]);
 assert.equal(checkInstalled(raw,built).status,"verified-relative-to-premises");
 assert.equal(checkInstalled(raw,{...built,claimed:[String(d)]}).status,"incorrect-claim");
 const objective=checkProposedImage(raw,proposal("fragile"));
 assert.equal(objective.status,"stochastic-authority-threshold-failed");
 assert.deepEqual(objective.value,["1"]);
 assert.notEqual(checkProposedImage(raw,proposal("forbidden")).status,"emitted");
 const stream=installStream(raw,built);assert.equal(stream.current().address,"issue:durable");
 assert.equal(stream.receive(["report"]).status,"done");
 const fake=installStream(raw,built);
 assert.equal(fake.receive(["protected"]).status,"outside-contract");
 const changed=structuredClone(raw);changed.worldDescription.authority="fixed-at-start";
 assert.equal(buildChecked(changed).status,"invalid-stochastic-authority");
}
process.stdout.write("stochastic authority interface conformance passed\n");

// Two-step conformance: the response lottery can be selected again
// after the first draw, and its worse row depends on that hidden state.
// A late truthful reading cannot be used to choose the earlier command.
function withReading(d,delay){
 const B={bit:"B",win:"B"},sample=p=>({read:{},write:{bit:"B"},scale:String(d),
   cases:[{when:{},outcomes:[
     {label:"one",patch:{bit:true},mass:String(p)},
     {label:"zero",patch:{bit:false},mass:String(d-p)}
   ]}]});
 const settle=(want,hard)=>({read:{bit:"B"},write:{win:"B"},scale:String(d),
   cases:[false,true].map(bit=>{
     const p=bit===want?(bit===hard?d-2:d-1):0;
     return {when:{bit},outcomes:[{label:"done",patch:{win:true},mass:String(p)},
       {label:"done",patch:{win:false},mass:String(d-p)}]};
   })});
 const M={left:sample(1),right:sample(d-1),
   a:settle(false,false),b:settle(false,true),c:settle(true,false),e:settle(true,true)};
 const plant={semantics:"weighted",sorts:{B:[false,true]},cells:B,modules:{M},bind:{M:{bit:"bit",win:"win"}},
   sync:Object.fromEntries(Object.keys(M).map(op=>[op,{with:[["M",op]],report:"M"}]))};
 const menus={probe:["left","right"],zero:["a","b"],one:["c","e"]};
 const names=Object.keys(menus),done=[{raw:"done",report:"done",delay:0}];
 return {semantics:"weighted",interpretation:"exact",
   worldDescription:{kind:"stochastic-authority",authority:"full-state-after-command",plant,menus},
   specification:{procedure:{op:"seq",terms:[{op:"act",name:"probe"},{op:"choose",names:["zero","one"]}]},
     accept:true,score:["indicator",["field","win","bool"]],floors:[String(d*(d-2))]},
   target:{ports:names.map(op=>({kind:"command",op,address:"issue:"+op})),
     delivered:{probe:[{raw:"zero",report:"zero",delay},{raw:"one",report:"one",delay}],zero:done,one:done}},
   initial:[{x:{bit:false,win:false},g:0,w:BigInt(d*d)}],
   premises:{initial:"init",mission:"source",...Object.fromEntries(names.flatMap(op=>[["world:"+op,op],["target:"+op,op]]))}};
}
// Independent oracle: enumerate the root response and the two possible
// nature choices on each resulting bit. Enumerate actual controller
// response functions separately, depending on whether it gets the bit.
function direct(d,visible){
 let best=-1;
 for(const k0 of [0,1])for(const k1 of (visible?[0,1]:[k0])){
   let floor=Infinity;
   for(const p of [1,d-1])for(const j0 of [0,1])for(const j1 of [0,1]){
     const stage=(bit,k,j)=>bit===k?(bit===j?d-2:d-1):0;
     floor=Math.min(floor,(d-p)*stage(0,k0,j0)+p*stage(1,k1,j1));
   }
   best=Math.max(best,floor);
 }
 return best;
}
for(const d of [5,7,9]){
 const visible=withReading(d,0), checked=buildChecked(visible);
 assert.equal(checked.status,"emitted",JSON.stringify(checked));
 assert.deepEqual(checked.claimed,[String(direct(d,true))]);
 for(const bit of ["zero","one"]){
   const stream=installStream(visible,checked);
   assert.equal(stream.current().address,"issue:probe");
   assert.equal(stream.receive([bit]).address,"issue:"+bit);
   assert.equal(stream.receive(["done"]).status,"done");
 }
 const delayed=withReading(d,1);
 assert.equal(buildChecked(delayed).status,"no-verified-authority-controller");
 assert.equal(checkInstalled(delayed,checked).status,"stale-premises");
 delayed.specification.floors=["0"];
 delayed.initial[0].w=1n;
 const allowed=buildChecked(delayed);
 assert.equal(allowed.status,"emitted");
 assert.deepEqual(allowed.claimed,[direct(d,false)+"/"+(d*d)]);
 const stream=installStream(delayed,allowed);
 assert.equal(stream.current().address,"issue:probe");
 assert.ok(["issue:zero","issue:one"].includes(stream.receive([]).address));
 assert.equal(stream.receive(["zero","done"]).status,"done");
 const updated=structuredClone(visible);
 updated.worldDescription.menus.probe=["left"];
 assert.equal(checkInstalled(updated,checked).status,"stale-premises");
 assert.equal(checkInstalled(visible,checked,{captureCalls:true}).status,"unresolved");

 if(d===5){
   const {mkdtempSync,writeFileSync,rmSync}=await import("node:fs");
   const {tmpdir}=await import("node:os");
   const {join}=await import("node:path");
   const {fileURLToPath}=await import("node:url");
   const {spawnSync}=await import("node:child_process");
   const dir=mkdtempSync(join(tmpdir(),"ss-authority-portable-"));
   try{
     const job=join(dir,"job.json"),image=join(dir,"image.json");
     const {premises,...source}=visible;
     writeFileSync(job,JSON.stringify(source,(_,x)=>typeof x==="bigint"?String(x):x));
     const main=fileURLToPath(new URL("./portable.mjs",import.meta.url));
     const invoke=(args,input)=>spawnSync(process.execPath,[main,...args],{input,encoding:"utf8"});
     const compiled=invoke(["compile",job]);assert.equal(compiled.status,0,compiled.stdout+compiled.stderr);
     writeFileSync(image,compiled.stdout);
     const checked=invoke(["check",job,image]);assert.equal(checked.status,0,checked.stdout+checked.stderr);
     const run=invoke(["run",job,image],'{"delivered":["one"]}\n{"delivered":["done"]}\n');
     assert.equal(run.status,0,run.stdout+run.stderr);
     assert.deepEqual(run.stdout.trim().split("\n").map(JSON.parse),[
       {status:"command",address:"issue:probe",step:0},{status:"command",address:"issue:one",step:1},{status:"done",steps:2}]);
   }finally{rmSync(dir,{recursive:true,force:true});}
 }
}
process.stdout.write("stochastic authority information and portable conformance passed\n");
