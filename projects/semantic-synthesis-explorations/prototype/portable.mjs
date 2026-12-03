import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {createInterface} from "node:readline";
import {advance} from "./core.mjs";
import {buildChecked,checkInstalled} from "./verify-installed.mjs";

const format="semantic-synthesis/image/v1";
const record=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
const exact=(x,keys)=>record(x)&&Object.keys(x).length===keys.length&&keys.every(k=>Object.hasOwn(x,k));
const issue=(status,reason)=>Object.assign(new Error(reason),{status});
const print=x=>process.stdout.write(JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v)+"\n");

function parse(text,status){
 try{return JSON.parse(new TextDecoder("utf-8",{fatal:true}).decode(text));}
 catch{throw issue(status,"expected UTF-8 JSON");}
}
function read(path,status){
 try{return readFileSync(path);}
 catch(e){throw issue(status,e.code??"file could not be read");}
}
function loadJob(path){
 const raw=read(path,"invalid-job");
 const spec=parse(raw,"invalid-job");
 if(!exact(spec,["worldDescription","specification","target","semantics","interpretation","initial"])||
    !record(spec.worldDescription)||!record(spec.specification)||!record(spec.target)||
    !record(spec.worldDescription.sync)||!record(spec.target.delivered)||!Array.isArray(spec.target.ports)||
    !spec.target.ports.every(p=>record(p)&&p.kind==="command"&&typeof p.op==="string"&&p.op.length&&
      typeof p.address==="string"&&p.address.length)||
    !["support","weighted"].includes(spec.semantics)||!["exact","outer"].includes(spec.interpretation)||
    !Array.isArray(spec.initial)||!spec.initial.length)
   throw issue("invalid-job","expected a finite declared world, specification, target and initial population");
 const initial=spec.initial.map(atom=>{
   if(!exact(atom,["x","g","w"])||!record(atom.x)||!Number.isSafeInteger(atom.g)||atom.g<0||
      typeof atom.w!=="string"||!/^[1-9][0-9]*$/.test(atom.w))
     throw issue("invalid-job","each initial atom needs state, scenario and positive decimal-string mass");
   return {...atom,w:BigInt(atom.w)};
 });
 const jobDigest=createHash("sha256").update(raw).digest("hex");
 // Premise names bind the complete byte-level job; they are not evidence
 // of the job's accuracy and do not make an edited image acceptable.
 const names=new Set([...Object.keys(spec.worldDescription.sync),...Object.keys(spec.target.delivered),
   ...spec.target.ports.flatMap(port=>typeof port?.op==="string"?[port.op]:[])]);
 const keys=["initial","mission",...[...names].flatMap(op=>["world:"+op,"target:"+op])];
 const premises=Object.fromEntries(keys.map(k=>[k,"job:"+jobDigest+":"+k]));
 return {jobDigest,input:{...spec,initial,premises}};
}

function verify(job,artifact){
 if(!exact(artifact,["format","jobDigest","image","receipt","claimed"])||artifact.format!==format||
    typeof artifact.jobDigest!=="string"||!Array.isArray(artifact.claimed))
   return {status:"invalid-artifact"};
 if(artifact.jobDigest!==job.jobDigest)return {status:"stale-job"};
 return checkInstalled(job.input,artifact,{diagnose:true});
}
function summarized(x){
 const {status,reason,holes,blocked,diagnostic,metrics,check}=x;
 return {status,reason,holes,blocked,diagnostic,metrics,check};
}
async function run(job,artifact){
 // A branch present elsewhere on a shared row can still be out of contract
 // at this history. The simple stream runner only admits exact exit domains.
 if(job.input.target.rowSemantics==="admitted-delivery")
   return {status:"outside-run-profile",reason:"the stream runner requires exact branch domains"};
 const check=verify(job,artifact);
 if(check.status!=="verified-relative-to-premises")return check;
 const stream=createInterface({input:process.stdin,crlfDelay:Infinity});
 const image=artifact.image;
 let pc=image.start, steps=0;
 function action(){
   if(image.rows[pc].done===true)return true;
   print({status:"command",address:image.rows[pc].port,step:steps});
   return false;
 }
 try{
   if(action())return {status:"done",steps};
   for await(const line of stream){
     let input;
     try {input=JSON.parse(line);}catch{return {status:"invalid-report",steps};}
     if(!exact(input,["delivered"])||!Array.isArray(input.delivered)||!input.delivered.every(r=>typeof r==="string"))
       return {status:"invalid-report",steps};
     const turn=advance(image,pc,JSON.stringify(input.delivered));
     if(turn.status!=="running")return {status:"outside-contract",steps};
     pc=turn.pc;steps++;
     if(action())return {status:"done",steps};
   }
   return {status:"awaiting-report",steps};
 } finally {stream.close();}
}

async function main([mode,jobPath,...args]){
 const valid=jobPath&&(mode==="compile"?args.length===0:(mode==="check"||mode==="run")&&args.length===1);
 if(!valid)return {status:"usage",commands:["compile JOB","check JOB IMAGE","run JOB IMAGE"]};
 const job=loadJob(jobPath);
 if(mode==="compile"){
   const candidate=buildChecked(job.input);
   if(candidate.status!=="emitted")return summarized(candidate);
   const {receipt,image,claimed}=candidate;
   const artifact={format,jobDigest:job.jobDigest,image,receipt,claimed};
   const check=verify(job,artifact);
   return check.status==="verified-relative-to-premises"?artifact:check;
 }
 const artifact=parse(read(args[0],"invalid-artifact"),"invalid-artifact");
 return mode==="check"?verify(job,artifact):run(job,artifact);
}

let result;
try{result=await main(process.argv.slice(2));}
catch(e){result={status:e.status??"invalid-input",reason:e.message};}
print(result);
if(result.format!==format&&!["verified-relative-to-premises","done"].includes(result.status))process.exitCode=1;
