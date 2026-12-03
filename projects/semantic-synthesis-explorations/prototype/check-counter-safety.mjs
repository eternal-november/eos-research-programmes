import assert from "node:assert/strict";
import {synthesizeCounterSafety} from "./counter-synthesis.mjs";
import {checkCounterImage,checkCounterObstruction,installCounterImage} from "./counter-verifier.mjs";
import {spawnSync} from "node:child_process";
import {mkdtempSync,readFileSync,rmSync,writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {resolve} from "node:path";
import {fileURLToPath} from "node:url";
const row=(coef,op,bound)=>({coef:coef.map(String),op,bound:String(bound)});
function job(drift=0){
 const modes=["p","q"],initial=modes.map(mode=>({mode,report:mode,where:[[row([1,0],"=",0)]]}));
 const rules=modes.map((mode,i)=>({from:mode,to:modes[1-i],command:mode,report:modes[1-i],
   where:[[row([-1,0,1,0],"=",drift),row([0,-1,0,1],"=",1)]]}));
 return {kind:"presburger-counter-safety",world:{dimension:2,modes,initial,rules},
   target:{initialReports:modes,reports:modes,ports:{p:"native:p",q:"native:q"}},
   specification:{bad:modes.map(mode=>({mode,where:[[row([1,0],">=",1)]]}))}};
}
{
 const input=job(),result=synthesizeCounterSafety(input);
 assert.equal(result.status,"counter-candidate",JSON.stringify(result));
 assert.equal(checkCounterImage(input,result.image).status,"verified-counter-image");
 const installed=installCounterImage(input,result.image);
 assert.deepEqual(installed.current(),{status:"awaiting-initial-report"});
 for(let j=0;j<512;j++){
   const mode=j%2?"q":"p";
   assert.deepEqual(installed.receive(mode),{status:"command",address:"native:"+mode});
 }
 assert.equal(installed.receive("unqualified").status,"outside-counter-contract");
}
{
 const input=job(1),loss=synthesizeCounterSafety(input);
 assert.equal(loss.status,"counter-obstruction",JSON.stringify(loss));
 assert.equal(checkCounterObstruction(input,loss).status,"verified-counter-obstruction");
 const forgery=structuredClone(loss);forgery.certificates.at(-1).why=null;
 assert.equal(checkCounterObstruction(input,forgery).status,"counter-obstruction-rejected");
}

const edge=(command,report,from,to,where=[[row([-1,1],"=",1)]])=>({command,report,from,to,where});
function hiddenModes(report="right"){
 return {kind:"presburger-counter-safety",
   world:{dimension:1,modes:["p","q","u","v"],initial:["p","q"].map(mode=>({mode,report:"entry",where:[[]]})),
     rules:[edge("initial","left","p","u"),edge("initial",report,"q","v"),
       edge("selectLeft","left","u","u"),edge("selectRight","right","v","v")]},
   target:{initialReports:["entry"],reports:["left","right","outside"],
     ports:{initial:"port:init",selectLeft:"port:left",selectRight:"port:right"}},specification:{bad:[]}};
}
{
 const g=hiddenModes("left"),loss=synthesizeCounterSafety(g);
 assert.equal(loss.status,"counter-obstruction",JSON.stringify(loss));
 assert.equal(checkCounterObstruction(g,loss).status,"verified-counter-obstruction");
 const separated=hiddenModes();
 assert.equal(checkCounterObstruction(separated,loss).status,"counter-obstruction-rejected");
}
{
 const g=hiddenModes();
 g.world.rules.splice(0,1,edge("initial","left","p","u",[[row([1,0],"=",0),row([-1,1],"=",1)]]),
   edge("initial","right","p","u",[[row([1,0],">",0),row([-1,1],"=",1)]]));
 const result=synthesizeCounterSafety(g);
 assert.deepEqual(result,{status:"counter-order-premise-failed",condition:"report-preserving simulation",
   command:"initial",report:"left"});
}
{
 const g=hiddenModes();
 g.world.rules[0].where=[[row([1,0],">",0),row([-1,1],"=",1)]];
 assert.deepEqual(synthesizeCounterSafety(g),{status:"counter-order-premise-failed",
   condition:"downward enabledness",command:"initial"});
}
{
 const input=hiddenModes();
 input.world.rules=[];
 const empty=structuredClone(input);
 empty.world.initial=[];
 assert.deepEqual(synthesizeCounterSafety(empty),{status:"empty-counter-entry"});
 const loss=synthesizeCounterSafety(input);
 assert.equal(loss.status,"counter-obstruction",JSON.stringify(loss));
 assert.equal(checkCounterObstruction(input,loss).status,"verified-counter-obstruction");
 assert.equal(loss.certificates.length,1);
 assert(loss.certificates[0].why.every(witness=>!Object.hasOwn(witness,"ref")));
}

const cli=fileURLToPath(new URL("./portable.mjs",import.meta.url)),work=mkdtempSync(resolve(tmpdir(),"counter-conformance-"));
try{
 const path=name=>resolve(work,name);
 const execute=(args,input="",env=process.env)=>{
   const r=spawnSync(process.execPath,[cli,...args],{input,env,encoding:"utf-8",timeout:120000});
   assert.ifError(r.error);
   assert.equal(r.signal,null,r.stderr);
   return r.stdout.trim().split("\n").map(line=>JSON.parse(line));
 };
 const write=(name,value)=>writeFileSync(path(name),JSON.stringify(value));
 write("job",hiddenModes());
 const [image]=execute(["compile",path("job")]);
 assert.equal(image.format,"semantic-synthesis/counter-image/v1",JSON.stringify(image));
 write("image",image);
 assert.equal(execute(["check",path("job"),path("image")])[0].status,"verified-counter-image");
 write("proposal",image.image);
 const [accepted]=execute(["accept",path("job"),path("proposal")]);
 assert.deepEqual(accepted,image);
 for(const report of ["left","right"]){
   const lines=["entry",report,report,"outside"].map(report=>JSON.stringify({report})).join("\n")+"\n";
   const trace=execute(["run",path("job"),path("image")],lines);
   assert.deepEqual(trace,[{status:"command",address:"port:init"},{status:"command",address:"port:"+report},
     {status:"command",address:"port:"+report},{status:"outside-counter-contract"}]);
 }
 const tampered=structuredClone(image);
 const start=tampered.image.initial[0][1];
 tampered.image.rows[start].reports=tampered.image.rows[start].reports.filter(([report])=>report!=="right");
 write("tampered",tampered);
 assert.equal(execute(["check",path("job"),path("tampered")])[0].status,"counter-image-rejected");
 assert.deepEqual(execute(["run",path("job"),path("tampered")],'{"report":"entry"}\n').map(x=>x.status),
   ["counter-image-rejected"]);
 writeFileSync(path("rebound"),readFileSync(path("job"),"utf-8")+"\n");
 assert.deepEqual(execute(["run",path("rebound"),path("image")],'{"report":"entry"}\n'),[{status:"stale-job"}]);
 assert.equal(execute(["compile",path("job")],"",{...process.env,PATH:work})[0].status,"unresolved-counter-synthesis");
 assert.equal(execute(["check",path("job"),path("image")],"",{...process.env,PATH:work})[0].status,"unresolved-counter-verification");
 assert.equal(execute(["run",path("job"),path("image")],'{"report":"entry"}\n',{...process.env,PATH:work})[0].status,
   "unresolved-counter-verification");
 write("loss-job",hiddenModes("left"));
 const [loss]=execute(["compile",path("loss-job")]);
 assert.equal(loss.format,"semantic-synthesis/counter-obstruction/v1",JSON.stringify(loss));
 write("loss",loss);
 assert.equal(execute(["check",path("loss-job"),path("loss")])[0].status,"verified-counter-obstruction");
 assert.deepEqual(execute(["run",path("loss-job"),path("loss")]),[{status:"counter-obstruction-not-executable"}]);
 console.log("counter-safety original-law premises, unbounded certificate, scoped loss, and portable dispatch conformance passed");
}finally{rmSync(work,{recursive:true,force:true});}
