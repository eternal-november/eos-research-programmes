import {readFileSync} from "node:fs";
import {compileStochasticConnected,checkedStochasticConnected,installStochasticConnected} from "./stochastic-connected-affine.mjs";
import {synthesizeConnectedAffine,checkConnectedAffine,installConnectedAffine} from "./connected-affine.mjs";
import {compileObservationDesign,checkObservationDesign,installObservationDesign} from "./observation-design.mjs";
import {compileOpenRunnerAssembly,checkOpenRunnerAssembly,installOpenRunnerAssembly} from "./open-runner-summary.mjs";
import {synthesizeHeldStochastic,acceptHeldStochastic,checkHeldStochastic,installHeldStochastic} from "./held-stochastic.mjs";
import {synthesizeEpistemicOpenAssembly} from "./epistemic-open-synthesis.mjs";
import {synthesizeOpenAssembly} from "./open-assembly-synthesis.mjs";
import {checkOpenAssembly,installOpenAssembly} from "./open-assembly.mjs";
import {createHash} from "node:crypto";
import {createInterface} from "node:readline";
import {synthesizeRationalFeedback} from "./rational-feedback-synthesis.mjs";
import {checkRationalCertificate,deriveRationalCertificate} from "./rational-feedback-verifier.mjs";
import {synthesizeCounterSafety} from "./counter-synthesis.mjs";
import {checkCounterImage,checkCounterObstruction,installCounterImage} from "./counter-verifier.mjs";
import {installRationalFeedback} from "./rational-feedback-stream.mjs";
import {installStream} from "./installed-stream.mjs";
import {buildChecked,checkInstalled,checkProposedImage} from "./verify-installed.mjs";

const format="semantic-synthesis/image/v1", rationalFormat="semantic-synthesis/rational-image/v1";
const stochasticConnectedFormat="semantic-synthesis/stochastic-connected-affine/v1";
const connectedAffineFormat="semantic-synthesis/connected-affine-open-assembly/v1";
const assemblyFormat="semantic-synthesis/open-assembly/v1";
const observationDesignFormat="semantic-synthesis/passive-observation-design/v1";
const openRunnerFormat="semantic-synthesis/open-runner-assembly/v1";
const mixedFormat="semantic-synthesis/held-stochastic/v1";
const counterFormat="semantic-synthesis/counter-image/v1", counterLossFormat="semantic-synthesis/counter-obstruction/v1";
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
 if(spec?.kind==="held-affine-lotteries")return {input:spec,jobDigest:createHash("sha256").update(raw).digest("hex"),mixed:true};
 if(spec?.kind==="open-runner-assembly")return {input:spec,jobDigest:createHash("sha256").update(raw).digest("hex"),openRunner:true};
 if(spec?.kind==="passive-observation-design")return {input:spec,jobDigest:createHash("sha256").update(raw).digest("hex"),observationDesign:true};
 if(spec?.kind==="stochastic-connected-affine")return {input:spec,jobDigest:createHash("sha256").update(raw).digest("hex"),stochasticConnected:true};
 if(spec?.kind==="connected-affine-open-assembly")return {input:spec,jobDigest:createHash("sha256").update(raw).digest("hex"),connectedAffine:true};
 if(spec?.kind==="open-controller-assembly")return {input:spec,jobDigest:createHash("sha256").update(raw).digest("hex"),assembly:true};
 if(spec?.kind==="presburger-counter-safety")return {input:spec,jobDigest:createHash("sha256").update(raw).digest("hex"),counter:true};
 if(spec?.kind==="rational-feedback")return {input:spec,jobDigest:createHash("sha256").update(raw).digest("hex"),rational:true};
 if(!exact(spec,["worldDescription","specification","target","semantics","interpretation","initial"])||
    !record(spec.worldDescription)||!record(spec.specification)||!record(spec.target)||
    !(spec.worldDescription.kind==="sampled-affine-flow"?
      record(spec.worldDescription.modes)&&record(spec.target.flowInterface):
      (record(spec.worldDescription.sync)||spec.worldDescription.kind==="stochastic-authority"&&record(spec.worldDescription.menus))&&record(spec.target.delivered))||
    !Array.isArray(spec.target.ports)||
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
 const names=new Set([...Object.keys(spec.worldDescription.sync??spec.worldDescription.modes??spec.worldDescription.menus??{}),...Object.keys(spec.target.delivered??{}),
   ...spec.target.ports.flatMap(port=>typeof port?.op==="string"?[port.op]:[])]);
 const keys=["initial","mission",...[...names].flatMap(op=>["world:"+op,"target:"+op])];
 const premises=Object.fromEntries(keys.map(k=>[k,"job:"+jobDigest+":"+k]));
 return {jobDigest,input:{...spec,initial,premises}};
}

function checkBinding(job,artifact){
 if(!exact(artifact,["format","jobDigest","image","receipt","claimed"])||artifact.format!==format||
    typeof artifact.jobDigest!=="string"||!Array.isArray(artifact.claimed))
   return {status:"invalid-artifact"};
 if(artifact.jobDigest!==job.jobDigest)return {status:"stale-job"};
 return null;
}
function verify(job,artifact){
 return checkBinding(job,artifact)??checkInstalled(job.input,artifact,{diagnose:true});
}
function summarized(x){
 const {status,reason,holes,blocked,diagnostic,metrics,check}=x;
 return {status,reason,holes,blocked,diagnostic,metrics,check};
}
async function run(job,artifact){
 const invalid=checkBinding(job,artifact);if(invalid)return invalid;
 return runCheckedStream(installStream(job.input,artifact));
}
async function runCheckedStream(machine){
 if(machine.status!=="ready")return machine;
 const stream=createInterface({input:process.stdin,crlfDelay:Infinity});
 try{
   let state=machine.current();
   if(state.status!=="command")return state;
   print(state);
   for await(const line of stream){
     let input;
     try {input=JSON.parse(line);}catch{return {status:"invalid-report",steps:state.step};}
     if(Object.hasOwn(state,"lowerStep")){
       if(!exact(input,["reply"]))return {status:"invalid-lower-report",steps:state.step};
       state=machine.receiveLower(input.reply);
     }else{
       if(!exact(input,state.hold?["delivered","elapsed"]:["delivered"]))return {status:"invalid-report",steps:state.step};
       state=machine.receive(input.delivered,input.elapsed);
     }
     if(state.status!=="command")return state;
     print(state);
   }
   return {status:"awaiting-report",steps:state.step};
 } finally {stream.close();}
}

async function rationalPortable(mode,job,args){
 if(mode==="compile"||mode==="accept"){
   if(mode==="compile"&&args.length)return {status:"unsupported-rational-solver-mode"};
   let image,certificate;
   if(mode==="compile"){
     const built=synthesizeRationalFeedback(job.input);
     if(built.status!=="emitted-rational-controller")return built;
     ({image,certificate}=built);
   }else{
     image=parse(read(args[0],"invalid-rational-proposal"),"invalid-rational-proposal");
     certificate=deriveRationalCertificate(job.input,image);
     if(certificate.status!=="rational-certificate")return certificate;
   }
   const verified=checkRationalCertificate(job.input,image,certificate);
   return verified.status==="verified-rational-image"?
     {format:rationalFormat,jobDigest:job.jobDigest,image,certificate}:verified;
 }
 const artifact=parse(read(args[0],"invalid-rational-artifact"),"invalid-rational-artifact");
 if(!exact(artifact,["format","jobDigest","image","certificate"])||artifact.format!==rationalFormat)
   return {status:"invalid-rational-artifact"};
 if(job.jobDigest!==artifact.jobDigest)return {status:"stale-job"};
 if(mode==="check")return checkRationalCertificate(job.input,artifact.image,artifact.certificate);
 const machine=installRationalFeedback(job.input,artifact);
 if(machine.status!=="ready")return machine;
 const stream=createInterface({input:process.stdin,crlfDelay:Infinity});
 try{
   let state=machine.current();
   for await(const line of stream){
     let input;
     try{input=JSON.parse(line);}catch{return {status:"invalid-numeric-report",step:state.step};}
     if(!exact(input,["report"]))return {status:"invalid-numeric-report",step:state.step};
     state=machine.receive(input.report);
     if(state.status!=="command")return state;
     print(state);
   }
   return {status:"awaiting-report",step:state.step};
 }finally{stream.close();}
}

async function counterPortable(mode,job,args){
 const imageArtifact=image=>({format:counterFormat,jobDigest:job.jobDigest,image});
 const lossArtifact=obstruction=>({format:counterLossFormat,jobDigest:job.jobDigest,obstruction});
 const checkCandidate=image=>{
   const check=checkCounterImage(job.input,image);
   return check.status==="verified-counter-image"?imageArtifact(image):check;
 };
 const checkLoss=obstruction=>{
   const check=checkCounterObstruction(job.input,obstruction);
   return check.status==="verified-counter-obstruction"?lossArtifact(obstruction):check;
 };
 if(mode==="compile"){
   if(args.length)return {status:"unsupported-counter-solver-mode"};
   const candidate=synthesizeCounterSafety(job.input);
   if(candidate.status==="counter-obstruction")return checkLoss(candidate);
   if(candidate.status==="counter-candidate")return checkCandidate(candidate.image);
   return candidate;
 }
 if(mode==="accept"){
   const candidate=parse(read(args[0],"invalid-counter-proposal"),"invalid-counter-proposal");
   return candidate?.status==="counter-obstruction"?checkLoss(candidate):checkCandidate(candidate);
 }
 const artifact=parse(read(args[0],"invalid-counter-artifact"),"invalid-counter-artifact");
 const positive=artifact?.format===counterFormat&&exact(artifact,["format","jobDigest","image"]);
 const negative=artifact?.format===counterLossFormat&&exact(artifact,["format","jobDigest","obstruction"]);
 if(!positive&&!negative)return {status:"invalid-counter-artifact"};
 if(job.jobDigest!==artifact.jobDigest)return {status:"stale-job"};
 if(mode==="check")return positive?checkCounterImage(job.input,artifact.image):
   checkCounterObstruction(job.input,artifact.obstruction);
 if(!positive)return {status:"counter-obstruction-not-executable"};
 const machine=installCounterImage(job.input,artifact.image);
 if(machine.status!=="ready")return machine;
 const stream=createInterface({input:process.stdin,crlfDelay:Infinity});
 try{
   let state=machine.current();
   for await(const line of stream){
     let input;
     try{input=JSON.parse(line);}catch{return {status:"invalid-counter-report"};}
     if(!exact(input,["report"])||typeof input.report!=="string")return {status:"invalid-counter-report"};
     state=machine.receive(input.report);
     if(state.status!=="command")return state;
     print(state);
   }
   return state.status==="command"?{status:"awaiting-report"}:state;
 }finally{stream.close();}
}

async function stochasticConnectedPortable(mode,job,args){
 const image=x=>({format:stochasticConnectedFormat,jobDigest:job.jobDigest,image:x});
 if(mode==="compile"){
   if(args.length)return {status:"unsupported-stochastic-connected-layout"};
   const r=compileStochasticConnected(job.input);
   return r.status==="stochastic-connected-synthesized"?image(r.image):r;
 }
 if(mode==="synthesize")return {status:"unsupported-stochastic-connected-layout"};
 if(mode==="accept"){
   const x=parse(read(args[0],"invalid-stochastic-connected-proposal"),"invalid-stochastic-connected-proposal");
   const r=checkedStochasticConnected(job.input,x);
   return r.status==="emitted"?image(r.image):r;
 }
 const a=parse(read(args[0],"invalid-stochastic-connected-artifact"),"invalid-stochastic-connected-artifact");
 if(!exact(a,["format","jobDigest","image"])||a.format!==stochasticConnectedFormat)
   return {status:"invalid-stochastic-connected-artifact"};
 if(a.jobDigest!==job.jobDigest)return {status:"stale-job"};
 if(mode==="run")return runCheckedStream(installStochasticConnected(job.input,a.image));
 const r=checkedStochasticConnected(job.input,a.image);
 return r.status==="emitted"?{status:"verified-relative-to-premises",value:r.claimed}:r;
}
async function connectedAffinePortable(mode,job,args){
 const artifact=image=>({format:connectedAffineFormat,jobDigest:job.jobDigest,image});
 if(mode==="compile"||mode==="synthesize"){
   if(mode==="compile"&&args.length)return {status:"unsupported-connected-affine-layout"};
   const sketch=mode==="synthesize"?parse(read(args[0],"invalid-assembly-sketch"),"invalid-assembly-sketch"):undefined;
   const r=synthesizeConnectedAffine(job.input,sketch);
   return r.status==="connected-affine-synthesized"?artifact(r.image):r;
 }
 if(mode==="accept"){
   const image=parse(read(args[0],"invalid-connected-affine-proposal"),"invalid-connected-affine-proposal");
   const checked=checkConnectedAffine(job.input,image);
   if(checked.status!=="verified-open-assembly")return checked;
   const installed=installConnectedAffine(job.input,image);
   return installed.status==="ready"?artifact(image):installed;
 }
 const a=parse(read(args[0],"invalid-connected-affine-artifact"),"invalid-connected-affine-artifact");
 if(!exact(a,["format","jobDigest","image"])||a.format!==connectedAffineFormat)
   return {status:"invalid-connected-affine-artifact"};
 if(a.jobDigest!==job.jobDigest)return {status:"stale-job"};
 return mode==="check"?checkConnectedAffine(job.input,a.image):
   runAssemblyStream(installConnectedAffine(job.input,a.image));
}
async function assemblyPortable(mode,job,args){
 if(mode==="compile"){
   if(args.length)return {status:"unsupported-open-assembly-layout"};
   const r=synthesizeEpistemicOpenAssembly(job.input);
   return r.status==="epistemic-open-assembly-synthesized"?
     {format:assemblyFormat,jobDigest:job.jobDigest,image:r.image}:r;
 }
 if(mode==="accept"){
   const image=parse(read(args[0],"invalid-assembly-proposal"),"invalid-assembly-proposal");
   const checked=checkOpenAssembly(job.input,image);
   return checked.status==="verified-open-assembly"?{format:assemblyFormat,jobDigest:job.jobDigest,image}:checked;
 }
 const artifact=parse(read(args[0],"invalid-assembly-artifact"),"invalid-assembly-artifact");
 if(!exact(artifact,["format","jobDigest","image"])||artifact.format!==assemblyFormat)
   return {status:"invalid-assembly-artifact"};
 if(artifact.jobDigest!==job.jobDigest)return {status:"stale-job"};
 if(mode==="check")return checkOpenAssembly(job.input,artifact.image);
 return runAssemblyStream(installOpenAssembly(job.input,artifact.image));
}
async function openRunnerPortable(mode,job,args){
 if(mode==="compile"){
   if(args.length)return {status:"unsupported-open-runner-layout"};
   const p=compileOpenRunnerAssembly(job.input);
   return p.status==="open-runner-assembly-compiled"?
     {format:openRunnerFormat,jobDigest:job.jobDigest,artifact:p.artifact}:p;
 }
 if(mode==="accept")return {status:"unsupported-open-runner-accept",reason:"compile from the authored upper sketch and checked lower runner"};
 const a=parse(read(args[0],"invalid-open-runner-artifact"),"invalid-open-runner-artifact");
 if(!exact(a,["format","jobDigest","artifact"])||a.format!==openRunnerFormat)return {status:"invalid-open-runner-artifact"};
 if(a.jobDigest!==job.jobDigest)return {status:"stale-job"};
 if(mode==="check")return checkOpenRunnerAssembly(job.input,a.artifact);
 return runAssemblyStream(installOpenRunnerAssembly(job.input,a.artifact));
}
async function runAssemblyStream(machine){
 if(machine.status!=="ready")return machine;
 const stream=createInterface({input:process.stdin,crlfDelay:Infinity});
 try{
   let state=machine.current();print(state);
   for await(const line of stream){
     let x;try{x=JSON.parse(line);}catch{return {status:"invalid-assembly-input"};}
     if(exact(x,["initial"]))state=machine.initialize(x.initial);
     else if(exact(x,["grant"])&&typeof x.grant==="string")state=machine.begin("grant",x.grant);
     else if(exact(x,["event"])&&typeof x.event==="string")state=machine.begin("event",x.event);
     else if(exact(x,["delivered"]))state=machine.receive(x.delivered);
     else return {status:"invalid-assembly-input"};
     if(!["open","command","awaiting-event-delivery"].includes(state.status))return state;
     print(state);
   }
   return {status:"awaiting-assembly-input",phase:state.status};
 }finally{stream.close();}
}

async function mixedPortable(mode,job,args){
 if(mode==="compile"||mode==="accept"){
   if(mode==="compile"&&args.length)return {status:"unsupported-held-synthesis-layout"};
   const r=mode==="compile"?synthesizeHeldStochastic(job.input):
     acceptHeldStochastic(job.input,parse(read(args[0],"invalid-held-proposal"),"invalid-held-proposal"));
   return r.artifact?{format:mixedFormat,jobDigest:job.jobDigest,artifact:r.artifact}:r;
 }
 const input=parse(read(args[0],"invalid-held-artifact"),"invalid-held-artifact");
 if(!exact(input,["format","jobDigest","artifact"])||input.format!==mixedFormat)return {status:"invalid-held-artifact"};
 if(input.jobDigest!==job.jobDigest)return {status:"stale-job"};
 if(mode==="check")return checkHeldStochastic(job.input,input.artifact);
 const machine=installHeldStochastic(job.input,input.artifact);
 if(machine.status!=="ready")return machine;
 const stream=createInterface({input:process.stdin,crlfDelay:Infinity});
 try{
   let state=machine.current();
   if(state.status!=="command")return state;
   print(state);
   for await(const line of stream){
     let report;try{report=JSON.parse(line);}catch{return {status:"invalid-held-report"};}
     state=machine.receive(report);
     if(state.status!=="command")return state;
     print(state);
   }
   return {status:"awaiting-held-report",steps:state.step};
 }finally{stream.close();}
}
async function observationDesignPortable(mode,job,args){
 if(mode==="compile"){
   if(args.length)return {status:"unsupported-observation-design-layout"};
   const p=compileObservationDesign(job.input);
   return p.status==="observation-designs-certified"?
     {format:observationDesignFormat,jobDigest:job.jobDigest,frontier:p.frontier,front:p.front}:p;
 }
 if(mode==="accept")return {status:"unsupported-observation-design-accept",reason:"compile from the supplied realizable routing family"};
 const a=parse(read(args[0],"invalid-observation-design-bundle"),"invalid-observation-design-bundle");
 if(!exact(a,["format","jobDigest","frontier","front"])||a.format!==observationDesignFormat||
    !Array.isArray(a.front)||!a.front.length)return {status:"invalid-observation-design-bundle"};
 if(a.jobDigest!==job.jobDigest)return {status:"stale-job"};
 if(mode==="check"){
   const checked=a.front.map(image=>checkObservationDesign(job.input,image));
   const fail=checked.find(x=>x.status!=="verified-observation-design");
   // Check certifies the listed images, not an untrusted search metadata claim.
   return fail??{status:"verified-observation-design-bundle",count:checked.length};
 }
 if(args.length===1&&a.front.length!==1)return {status:"choose-observation-design",options:a.front.length};
 const index=args.length===1?0:Number(args[1]);
 if(!Number.isSafeInteger(index)||index<0||index>=a.front.length)return {status:"invalid-observation-design-index"};
 return runAssemblyStream(installObservationDesign(job.input,a.front[index]));
}
async function main([mode,jobPath,...args]){
 const valid=jobPath&&(mode==="compile"?(args.length===0||args.length===1&&args[0]==="--table"):
   ((mode==="check"||mode==="run"||mode==="accept"||mode==="synthesize")&&args.length===1||
   mode==="run"&&args.length===2&&/^(0|[1-9][0-9]*)$/.test(args[1])));
 if(!valid)return {status:"usage",commands:["compile JOB [--table]","synthesize JOB SKETCH","accept JOB PROPOSAL","check JOB IMAGE","run JOB IMAGE"]};
 const job=loadJob(jobPath);
 if(mode==="run"&&args.length>1&&!job.observationDesign)return {status:"unsupported-run-index"};
 if(job.stochasticConnected)return stochasticConnectedPortable(mode,job,args);
 if(job.connectedAffine)return connectedAffinePortable(mode,job,args);
 if(mode==="synthesize"){
   if(!job.assembly)return {status:"unsupported-synthesis-profile"};
   const sketch=parse(read(args[0],"invalid-assembly-sketch"),"invalid-assembly-sketch");
   const result=synthesizeOpenAssembly(job.input,sketch);
   return result.status==="open-assembly-synthesized"?
     {format:assemblyFormat,jobDigest:job.jobDigest,image:result.image}:result;
 }
 if(job.observationDesign)return observationDesignPortable(mode,job,args);
 if(job.openRunner)return openRunnerPortable(mode,job,args);
 if(job.mixed)return mixedPortable(mode,job,args);
 if(job.assembly)return assemblyPortable(mode,job,args);
 if(job.counter)return counterPortable(mode,job,args);
 if(job.rational)return rationalPortable(mode,job,args);
 if(mode==="accept"){
   const proposal=parse(read(args[0],"invalid-proposal"),"invalid-proposal");
   const accepted=checkProposedImage(job.input,proposal);
   if(accepted.status!=="emitted")return summarized(accepted);
   const {image,receipt,claimed}=accepted;
   return {format,jobDigest:job.jobDigest,image,receipt,claimed};
 }
 if(mode==="compile"){
   const options=args[0]==="--table"?{solveTable:(await import("./solve-smt2.mjs")).solveSMTTable}:undefined;
   const candidate=buildChecked(job.input,options);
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
if(![format,rationalFormat,counterFormat,counterLossFormat,assemblyFormat,mixedFormat,openRunnerFormat,observationDesignFormat,connectedAffineFormat,stochasticConnectedFormat].includes(result.format)&&
   !["verified-relative-to-premises","verified-rational-image","verified-counter-image","verified-open-assembly",
      "verified-counter-obstruction","verified-held-stochastic-image","verified-open-runner-image","verified-observation-design-bundle","done"].includes(result.status))process.exitCode=1;
