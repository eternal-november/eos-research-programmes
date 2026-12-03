import {show,add} from "./rational.mjs";
import {parseLinearRat,linearBudget,value,holds} from "./linear-projection.mjs";
import {readRationalJob,decodeImage,checkRationalCertificate} from "./rational-feedback-verifier.mjs";

function installRationalFeedback(raw,candidate){
 let job,artifact;
 try{job=structuredClone(raw);artifact=structuredClone(candidate);}catch{return {status:"invalid-rational-installation"};}
 const proof=checkRationalCertificate(job,artifact?.image,artifact?.certificate);
 if(proof.status!=="verified-rational-image")return proof;
 const tick=linearBudget(),model=readRationalJob(job,tick),rows=decodeImage(artifact.image,model,tick);
 let step=0,env=new Map(),current={status:"awaiting-report",step:0};
 function receive(report){
   if(current.status!=="command"&&current.status!=="awaiting-report")return {...current};
   const ids=model.report[step];
   if(!Array.isArray(report)||report.length!==ids.length)
     return current={status:"invalid-numeric-report",step};
   const xs=Array.from(report,x=>parseLinearRat(x));
   if(xs.some(x=>x===null))
     return current={status:"invalid-numeric-report",step};
   ids.forEach((id,i)=>env.set(id,xs[i]));
   if(step===rows.length)return current={status:"done",steps:step};
   const piece=rows[step].find(p=>p.guard.some(rows=>holds(rows,env)));
   if(!piece)return current={status:"outside-rational-controller-domain",step};
   const values=piece.argument.map(({a,b})=>add(value(a,env),b));
   model.argument[step].forEach((id,i)=>env.set(id,values[i]));
   current={status:"command",address:model.cuts[step].address,argument:values.map(show),step};
   step++;
   return structuredClone(current);
 }
 return {status:"ready",current:()=>structuredClone(current),receive};
}
export {installRationalFeedback};
