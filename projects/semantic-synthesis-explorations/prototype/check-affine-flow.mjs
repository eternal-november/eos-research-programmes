import assert from "node:assert/strict";
import {prepareAffineFlow} from "./affine-flow.mjs";
import {parseRat,show,cmp} from "./rational.mjs";

// Algebraic interface conformance. For A=0, all supported affine inputs
// reduce to X+t*b+t*D; test signs, dimensions and rational endpoints
// against that closed form, separately from the matrix/mesh code.
for(let n=1;n<=6;n++)for(let m=-3;m<=3;m++){
 const zero=Array(n).fill("0");
 const b=Array.from({length:n},(_,i)=>String(i+m));
 const X=[zero,Array.from({length:n},(_,i)=>String(m-i))];
 const D=[zero,Array.from({length:n},(_,i)=>String(i-m))];
 const l=Array.from({length:n},(_,i)=>String(i%2===0?m+1:-m-2));
 const ax=(u,v)=>u.reduce((r,x,i)=>r+Number(x)*Number(v[i]),0);
 const x=Math.max(...X.map(v=>ax(l,v))), bScore=ax(l,b), d=Math.max(...D.map(v=>ax(l,v)));
 const law=prepareAffineFlow({matrix:Array(n).fill(zero),drift:b,disturbances:D});
 const actual=law.supportWindow(X,l,["3/2","3/2"],{order:0,segments:4});
 assert.equal(actual.status,"bounded");
 assert.equal(cmp(actual.lower,parseRat((2*x+3*(bScore+d))+"/2")),0n);
 assert.deepEqual(actual.lower,actual.upper);
 const tube=law.supportWindow(X,l,["0","3/2"],{order:0,segments:4});
 assert.equal(cmp(tube.lower,parseRat(Math.max(2*x,2*x+3*(bScore+d))+"/2")),0n);
 assert.ok(cmp(tube.upper,tube.lower)>=0n);
}
// Nilpotent shear family: the transpose exponential and drift integral
// terminate exactly. Compare with the symbolic coordinate formula.
for(let k=-4;k<=4;k++){
 const A=[["0",String(k)],["0","0"]],b=["1","2"],X=[["3","4"]];
 const law=prepareAffineFlow({matrix:A,drift:b,disturbances:[["0","0"]]});
 const v=law.supportWindow(X,["1","0"],["1/2","1/2"],{order:1,segments:5});
 assert.equal(v.status,"bounded");
 assert.equal(cmp(v.upper,parseRat((14+9*k)+"/4")),0n,JSON.stringify({upper:show(v.upper),k}));
 assert.deepEqual(v.lower,v.upper);
}
// A positive exponential's truncation tail is not exact. Disallow an
// arithmetic regime without a convergent geometric tail witness.
const positive=prepareAffineFlow({matrix:[["1"]],drift:["0"],disturbances:[["0"]]});
assert.equal(positive.supportWindow([["1"]],["1"],["2","2"],{order:0,segments:2}).status,"uncertified");
const e=positive.supportWindow([["1"]],["1"],["1","1"],{order:10,segments:2});
assert.ok(cmp(e.lower,parseRat("2718281/1000000"))>0n);
assert.ok(cmp(e.upper,parseRat("2718282/1000000"))<0n);
process.stdout.write("affine flow support interface conformance passed\n");

if(process.argv.includes("--sampled-controller")){
 const {buildChecked,checkInstalled,checkProposedImage}=await import("./verify-installed.mjs");
 const {installStream}=await import("./installed-stream.mjs");
 const {deriveInstalledFragment}=await import("./fragment-law.mjs");
 const {mkdtempSync,rmSync,writeFileSync}=await import("node:fs");
 const {tmpdir}=await import("node:os");
 const {join}=await import("node:path");
 const {fileURLToPath}=await import("node:url");
 const {spawnSync}=await import("node:child_process");
 // Differential conformance against a symbolic class, not a domain case:
 // x'=y+c, y'=-2, so x(t)=x(0)+(y(0)+c)t-t^2.
 // Both modes can meet the terminal region at t=1. With x(0)>=0 and
 // y(0)>=1, c=0 crosses x=1/8 at t=1/2. A negative c below -1
 // keeps the whole tube below that facet for the declared initial box.
 for(const offset of ["-1","-9/8"]){
   const mode=c=>({matrix:[["0","1"],["0","0"]],drift:[c,"-2"],disturbances:[["0","0"]]});
   const raw={semantics:"support",interpretation:"outer",
     worldDescription:{kind:"sampled-affine-flow",semantics:"support",
       grid:[["-4","-2","-1/2","0","1/64","1/8","1/4","4"],["-4","-2","0","1","21/20","3"]],
       modes:{bare:mode("0"),guarded:mode(offset)},precision:{order:4,segments:96}},
     specification:{procedure:{op:"choose",names:["bare","guarded"]},accept:true,score:0,floors:["0"],
       flowSafety:[{normal:["1","0"],bound:"1/8"}],flowGoal:[{normal:["1","0"],bound:"1/4"}]},
     target:{ports:[{kind:"command",op:"bare",address:"hold:bare"},{kind:"command",op:"guarded",address:"hold:guarded"}],
       flowInterface:{sample:"at-hold-end",reportAxes:[1],holds:{bare:["1","1"],guarded:["1","1"]}}},
     initial:[{x:{cell:"3,3"},g:0,w:1n}],
     premises:{initial:"initial",mission:"source","world:bare":"b","world:guarded":"g","target:bare":"tb","target:guarded":"tg"}};
   const built=buildChecked(raw);
   assert.equal(built.status,"emitted",JSON.stringify(built));
   assert.equal(built.image.rows[0].port,"hold:guarded");
   assert.equal(checkInstalled(raw,built).status,"verified-relative-to-premises");
   const stream=installStream(raw,built);
   assert.equal(stream.current().address,"hold:guarded");
   assert.deepEqual(stream.current().hold,["1","1"]);
   assert.equal(stream.receive(["sample:[1]"],"1").status,"done");
   const tooLate=installStream(raw,built);
   assert.equal(tooLate.receive(["sample:[1]"],"101/100").status,"outside-hold-contract");
   assert.equal(tooLate.receive(["sample:[1]"],"1").status,"outside-hold-contract");
   const only={...raw,specification:{...raw.specification,procedure:{op:"act",name:"bare"}}};
   const rejected=buildChecked(only);
   assert.equal(rejected.status,"unresolved",JSON.stringify(rejected));
   assert.equal(rejected.holes[0].requires.sort,"certified continuous invariant over hold");
   const without={...only,specification:{...only.specification,flowSafety:[]}};
   const terminal=buildChecked(without);
   assert.equal(terminal.status,"emitted");
   assert.notEqual(checkProposedImage(only,terminal.image).status,"emitted");
   if(offset==="-1"){
     const dir=mkdtempSync(join(tmpdir(),"ss-flow-portable-"));
     try{
       const job=join(dir,"job.json"), image=join(dir,"image.json");
       const {premises,...source}=raw;
       writeFileSync(job,JSON.stringify(source,(_,x)=>typeof x==="bigint"?String(x):x));
       const main=fileURLToPath(new URL("./portable.mjs",import.meta.url));
       const invoke=(args,input)=>spawnSync(process.execPath,[main,...args],{encoding:"utf8",input});
       const compiled=invoke(["compile",job]);
       assert.equal(compiled.status,0,compiled.stderr+compiled.stdout);
       writeFileSync(image,compiled.stdout);
       const checked=invoke(["check",job,image]);
       assert.equal(JSON.parse(checked.stdout).status,"verified-relative-to-premises");
       const driver=invoke(["run",job,image],JSON.stringify({delivered:["sample:[1]"],elapsed:"1"})+"\n");
       assert.equal(driver.status,0,driver.stderr+driver.stdout);
       assert.deepEqual(driver.stdout.trim().split("\n").map(JSON.parse),[
         {status:"command",address:"hold:guarded",step:0,hold:["1","1"]},{status:"done",steps:1}]);
       const late=invoke(["run",job,image],JSON.stringify({delivered:["sample:[1]"],elapsed:"1001/1000"})+"\n");
       assert.equal(late.status,1,late.stderr+late.stdout);
       assert.equal(JSON.parse(late.stdout.trim().split("\n").at(-1)).status,"outside-hold-contract");
     }finally{rmSync(dir,{recursive:true,force:true});}
   }
   assert.equal(deriveInstalledFragment(raw,built).requires,"fragment law preserving the sampled hold protocol");
   const changedDwell=structuredClone(raw);
   changedDwell.target.flowInterface.holds.guarded=["1","2"];
   assert.equal(checkInstalled(changedDwell,built).status,"stale-premises");
   if(process.argv.includes("--native-law-transport")){
     const {installNativeLawTransport}=await import("./installed-stream.mjs");
     const {checkNativeLawTransport}=await import("./native-law-transport.mjs");
     const old=structuredClone(raw);
     old.worldDescription.modes.guarded.disturbances=[["-1/64","0"],["1/64","0"]];
     old.target.flowInterface.holds.guarded=["1","101/100"];
     const anchor=buildChecked(old);
     assert.equal(anchor.status,"emitted",JSON.stringify(anchor));
     const revised=structuredClone(old);
     revised.target.flowInterface.holds.guarded=["1","1"];
     const changed=revised.worldDescription.modes.guarded;
     changed.matrix[0][0]="1/256";
     changed.disturbances=[["0","0"]];
     revised.worldDescription.modes.bare.drift[0]="9";
     revised.premises["world:guarded"]="law:new";
     const direct=checkProposedImage(revised,anchor.image);
     assert.equal(direct.status,"emitted",JSON.stringify(direct));
     const proof=checkNativeLawTransport(old,revised,anchor);
     assert.equal(proof.status,"verified-native-law-transport",JSON.stringify(proof));
     assert.deepEqual(proof.image,anchor.image);
     assert.deepEqual(proof.witnesses.map(w=>w.command),["guarded"]);
     const machine=installNativeLawTransport(old,revised,anchor);
     assert.deepEqual(machine.current().hold,["1","1"]);
     assert.equal(machine.receive(["sample:[1]"],"1").status,"done");
     const late=installNativeLawTransport(old,revised,anchor);
     assert.equal(late.receive(["sample:[1]"],"101/100").status,"outside-hold-contract");
     changed.drift[0]="3";
     assert.equal(checkNativeLawTransport(old,revised,anchor).status,"native-transport-refused");
   }
   const badDriver=structuredClone(raw);badDriver.target.flowInterface.sample="some-time-later";
   assert.equal(buildChecked(badDriver).status,"unresolved");
 }
 process.stdout.write("sampled affine controller interface conformance passed\n");
}
