import assert from "node:assert/strict";
import {spawn,spawnSync} from "node:child_process";
import {mkdtempSync,rmSync,writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {createInterface} from "node:readline";
import {fileURLToPath} from "node:url";

const script=fileURLToPath(new URL("./portable.mjs",import.meta.url));
function call(args,input=""){
 const r=spawnSync(process.execPath,[script,...args],{input,encoding:"utf8",timeout:90000,maxBuffer:2**20});
 if(r.error)throw r.error;
 const records=r.stdout.trim().split("\n").filter(Boolean).map(JSON.parse);
 return {code:r.status,records};
}
async function play(job,image,driver){
 const child=spawn(process.execPath,[script,"run",job,image],{stdio:["pipe","pipe","inherit"]});
 let detail;
 const timeout=setTimeout(()=>child.kill(),15000);
 const exited=new Promise((resolve,reject)=>{
   child.once("error",reject);child.once("close",resolve);
 });
 const observed=[];
 try{
   for await(const line of createInterface({input:child.stdout,crlfDelay:Infinity})){
     detail=JSON.parse(line);
     if(detail.status!=="command"){child.stdin.end();continue;}
     assert.equal(detail.step,observed.length);
     observed.push(detail.address);
     child.stdin.write(JSON.stringify({delivered:driver(detail.address)})+"\n");
   }
   assert.equal(await exited,0,JSON.stringify(detail));
   assert.equal(detail.status,"done");
   assert.equal(detail.steps,observed.length);
   return observed;
 }finally{
   clearTimeout(timeout);if(child.exitCode===null)child.kill();
 }
}

async function checkPortable(model,{score,replay,driver,mutate,rejection,table=false}){
 const root=mkdtempSync(join(tmpdir(),"semantic-portable-"));
 try{
   const job=join(root,"job.json"), image=join(root,"image.json");
   // No premise strings, compiled objects, or callbacks cross the job boundary.
   const {worldDescription,specification,target,semantics,interpretation,initial}=model;
   const body=JSON.stringify({worldDescription,specification,target,semantics,interpretation,
     initial:initial.map(a=>({...a,w:String(a.w)}))});
   writeFileSync(job,body+"\n");
   const result=call(["compile",job,...(table?["--table"]:[])]), artifact=result.records[0];
   assert.equal(result.code,0,JSON.stringify(result));
   assert.equal(artifact.format,"semantic-synthesis/image/v1");
   assert.deepEqual(artifact.claimed,[String(score)]);
   writeFileSync(image,JSON.stringify(artifact)+"\n");
   const accepted=call(["check",job,image]);
   assert.equal(accepted.code,0);
   assert.equal(accepted.records[0].status,"verified-relative-to-premises");
   assert.equal(replay(artifact.image),score);
   const trace=await play(job,image,driver);

   const changed=join(root,"changed.json");
   writeFileSync(changed,body+"\n\n"); // even a byte-only source change must be re-bound
   const stale=call(["run",changed,image]);assert.equal(stale.code,1);
   assert.deepEqual(stale.records,[{status:"stale-job"}]);
   const wrong=join(root,"wrong-image.json"), altered=structuredClone(artifact);
   mutate(altered.image);writeFileSync(wrong,JSON.stringify(altered));
   const refused=call(["run",job,wrong]);
   assert.equal(refused.code,1);
   assert.equal(refused.records.length,1);
   assert.equal(refused.records[0].status,rejection);
   const outside=call(["run",job,image],JSON.stringify({delivered:["not a possible vector here"]})+"\n");
   assert.equal(outside.code,1);
   assert.deepEqual(outside.records.map(record=>record.status),["command","outside-contract"]);
   return {portableScore:score,liveCommands:trace,changedJob:"refused",changedImage:"refused before first command"};
 }finally{rmSync(root,{recursive:true,force:true});}
}
export {checkPortable};
