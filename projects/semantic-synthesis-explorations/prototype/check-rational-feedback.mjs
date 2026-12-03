import {synthesizeRationalFeedback} from "./rational-feedback-synthesis.mjs";
import {installRationalFeedback} from "./rational-feedback-stream.mjs";
import assert from "node:assert/strict";
import {deriveRationalCertificate,checkRationalCertificate} from "./rational-feedback-verifier.mjs";
const row=(coef,bound,strict=false)=>({coef:coef.map(String),bound:String(bound),strict});
function jobs(k,e,exact=true){
 const cap=1+k+e;
 // x0-y0 is in [-e,e]; x1=x0-ku; y1=x1; stage and terminal range [-e,e].
 // Two halfspace rows state each equality. This is a typed conformance
 // family for the algebra and interface, not a modeled application.
 const init=[[row([1,-1],e),row([-1,1],e),row([0,1],cap),row([0,-1],cap)]];
 const R=[[row([-1,k,1,0],0),row([1,-k,-1,0],0),row([0,0,1,-1],0),row([0,0,-1,1],0)]];
 const range=[[row([0,0,1,0],e),row([0,0,-1,0],e)]];
 const value={kind:"rational-feedback",world:{state:1,initial:init,steps:[R]},
  target:{report:1,argument:1,addresses:["given/param"],allowed:[[[]]]},
  specification:{safe:[range],goal:[[row([1],e),row([-1],e)]]}};
 const image={kind:"guarded-rational-affine/v1",phases:[{address:"given/param",pieces:[
   {guard:[row([1],0,true)],argument:[["1/"+k,"0"]]},
   {guard:[row([-1],0)],argument:[["1/"+k,exact?"0":"1"]]}
 ]}]};
 return {value,image};
}
for(const k of [1,2,3,5,8])for(const e of [0,1,4]){
 const {value,image}=jobs(k,e), proof=deriveRationalCertificate(value,image);
 assert.equal(proof.status,"rational-certificate",JSON.stringify(proof));
 assert.equal(checkRationalCertificate(value,image,proof).status,"verified-rational-image");
 const wrong=jobs(k,e,false).image;
 assert.equal(deriveRationalCertificate(value,wrong).status,"unverified-rational-image");
 assert.notEqual(checkRationalCertificate(value,wrong,proof).status,"verified-rational-image");
 const uncovered=structuredClone(image);uncovered.phases[0].pieces[1].guard[0].strict=true;
 assert.equal(deriveRationalCertificate(value,uncovered).requirement,"actual-report-coverage");
 const disabled=structuredClone(value);disabled.world.steps[0][0].push(row([0,1,0,0],0));
 assert.equal(deriveRationalCertificate(disabled,image).requirement,"native-command-enablement");
 const forge=structuredClone(proof);
 const witness=forge.groups.flat().find(c=>c.length>0);
 if(witness){witness[0][1]="-1";assert.equal(checkRationalCertificate(value,image,forge).status,"rejected-rational-certificate");}
 const hidden=structuredClone(image);hidden.phases[0].pieces[0].argument[0].push("1");
 assert.notEqual(deriveRationalCertificate(value,hidden).status,"rational-certificate");
 const changed=structuredClone(image);changed.phases[0].address="other";
 assert.notEqual(deriveRationalCertificate(value,changed).status,"rational-certificate");
}
console.log("rational controller certificate, strict coverage, per-state enablement, and rejected hidden coordinates passed");

for(const k of [1,2,3,5])for(const e of [0,1,2]){
 const {value}=jobs(k,e),out=synthesizeRationalFeedback(value);
 assert.equal(out.status,"emitted-rational-controller",JSON.stringify(out));
 const runtime=installRationalFeedback(value,out);
 assert.equal(runtime.current().status,"awaiting-report");
 const issued=runtime.receive(["1/2"]);
 assert.deepEqual(issued,{status:"command",address:"given/param",argument:["1/"+2*k],step:0});
 assert.equal(runtime.receive(["0"]).status,"done");
 const miss=structuredClone(value);
 miss.world.steps[0][0].push(row([1,0,0,0],0));
 assert.equal(synthesizeRationalFeedback(miss).status,"no-policy-in-exact-rational-profile");
}
console.log("exact causal parameter synthesis and parameter-bearing dispatch passed");


function multicut(){
 const row=(a,b=0,s=false)=>({coef:a.map(String),bound:String(b),strict:s});
 const eq=a=>[row(a),row(a.map(x=>-x))];
 const I=[[row([1,-1],1),row([-1,1],1),row([0,1],1,true),row([0,-1],1,true)]];
 // x1 = x0-u00, x2 = x1+u10; the intermediate report is always zero.
 const steps=[[[...eq([-1,1,0,1,0]),...eq([0,0,0,0,1])]],
              [[...eq([-1,-1,0,1,0]),...eq([0,0,0,0,1])]]];
 const allowed=[[[...eq([0,1,-1])]],
   [[...eq([0,-1,0,0,0,1]),row([0,0,0,0,0,1],1,true),row([0,0,0,0,0,-1],1,true)]]];
 const safe=[[[row([0,0,0,1,0],1),row([0,0,0,-1,0],1)]],[[]]];
 return {kind:"rational-feedback",world:{state:1,initial:I,steps},
   target:{report:1,argument:2,addresses:["given/vector-0","given/vector-1"],allowed},
   specification:{safe,goal:[[row([1],1),row([-1],1)]]}};
}
{
 const job=multicut(),out=synthesizeRationalFeedback(job);
 assert.equal(out.status,"emitted-rational-controller",JSON.stringify(out));
 assert.equal(checkRationalCertificate(job,out.image,out.certificate).status,"verified-rational-image");
 for(const report of ["-1/2","0","2/3"]){
   const runtime=installRationalFeedback(job,out);
   assert.deepEqual(runtime.receive([report]).argument,[report,report]);
   assert.deepEqual(runtime.receive(["0"]).argument,["0",report]);
   assert.equal(runtime.receive(["0"]).status,"done");
 }
 const impossible=structuredClone(job);
 // Cover bequeaths x0 at several hidden states for each y0. The new
 // cap makes one of these states disabled despite another having a
 // legal transition under the same numeric report.
 impossible.world.steps[0][0].push(row([1,0,0,0,0],0));
 assert.equal(synthesizeRationalFeedback(impossible).status,"no-policy-in-exact-rational-profile");
}
console.log("vector, strict and prior-command history conformance passed");


{
 const {mkdtempSync,writeFileSync,rmSync}=await import("node:fs");
 const {tmpdir}=await import("node:os");
 const {join}=await import("node:path");
 const {fileURLToPath}=await import("node:url");
 const {spawnSync}=await import("node:child_process");
 const dir=mkdtempSync(join(tmpdir(),"ss-rational-portable-"));
 try{
   const {value,image}=jobs(3,1), job=join(dir,"job.json"), saved=join(dir,"image.json"), proposal=join(dir,"proposal.json");
   writeFileSync(job,JSON.stringify(value));writeFileSync(proposal,JSON.stringify(image));
   const main=fileURLToPath(new URL("./portable.mjs",import.meta.url));
   const invoke=(args,input)=>spawnSync(process.execPath,[main,...args],{input,encoding:"utf8"});
   for(const action of ["compile","accept"]){
     const made=invoke([action,job,...(action==="accept"?[proposal]:[])]);
     assert.equal(made.status,0,made.stdout+made.stderr);
     writeFileSync(saved,made.stdout);
     assert.equal(invoke(["check",job,saved]).status,0);
     const d=10n**132n+1n;
     const r=invoke(["run",job,saved],JSON.stringify({report:["1/"+d]})+"\n"+JSON.stringify({report:["0"]})+"\n");
     assert.equal(r.status,0,r.stdout+r.stderr);
     assert.deepEqual(r.stdout.trim().split("\n").map(JSON.parse),[
       {status:"command",address:"given/param",argument:["1/"+(3n*d)],step:0},
       {status:"done",steps:1}
     ]);
     const bad=invoke(["run",job,saved],'{"report":[0.5]}\n');
     assert.equal(JSON.parse(bad.stdout).status,"invalid-numeric-report");
   }
   writeFileSync(job,JSON.stringify(value)+"\n");
   assert.equal(JSON.parse(invoke(["check",job,saved]).stdout).status,"stale-job");
 }finally{rmSync(dir,{recursive:true,force:true});}
}
console.log("portable compile, external accept, check, exact rational dispatch and source binding passed");
