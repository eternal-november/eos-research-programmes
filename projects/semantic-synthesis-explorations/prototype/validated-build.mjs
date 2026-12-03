import {spawnSync} from "node:child_process";
import {fileURLToPath} from "node:url";
import {buildChecked} from "./verify-installed.mjs";

const validator=fileURLToPath(new URL("./Validator.lean",import.meta.url));

function hasReceive(source){
 return source?.op==="receive"||source?.op==="seq"&&Array.isArray(source.terms)&&source.terms.some(hasReceive);
}
function serialized(input,image){
 const {worldDescription,specification,initial,semantics,interpretation,target}=input;
 if(hasReceive(specification?.procedure))throw Error("the independent validator does not check authored report cases");
 if(Object.hasOwn(worldDescription??{},"deterministicLaws")||
    Object.values(worldDescription?.modules??{}).some(commands=>Object.values(commands??{}).some(op=>Object.hasOwn(op??{},"law"))))
   throw Error("the independent validator currently requires original enumerated world tables");
 if(Object.values(target?.delivered??{}).some(rules=>Array.isArray(rules)&&
    rules.some(rule=>Array.isArray(rule?.delay))))
   throw Error("the independent validator currently requires fixed target delivery delays");
 if(Object.hasOwn(specification??{},"conditionalFloors"))
   throw Error("the independent validator currently starts with the unconditioned population");
 if(Object.hasOwn(specification??{},"responses"))
   throw Error("the independent validator does not check response clauses");
 if(target?.rowSemantics==="admitted-delivery")
   throw Error("the independent validator currently checks exact branch domains only");
 if(!worldDescription||!specification||!target||!Array.isArray(initial)||
    Object.hasOwn(input,"world")||Object.hasOwn(input,"source")||Object.hasOwn(input,"doctrine")||Object.hasOwn(input,"worldProviders"))
  throw Error("the independent validator needs original finite world and specification data");
 if(initial.some(a=>typeof a.w!=="bigint"))throw Error("expected exact integer initial mass");
 return JSON.stringify({worldDescription,specification,initial:initial.map(a=>({x:a.x,g:a.g,w:String(a.w)})),
  semantics,interpretation,target,image});
}

function validateEmitted(input,image,{lean="lean"}={}){
 let request;
 try{request=serialized(input,image);}catch(e){return {status:"outside-validator-profile",reason:e.message};}
 const run=spawnSync(lean,["--run",validator],{input:request,encoding:"utf8",timeout:90000,maxBuffer:1024*1024});
 if(run.error||run.signal||run.status===null)
   return {status:"validator-unavailable",reason:run.error?.message??run.signal??"no completion"};
 if(run.status!==0){
   const reason=run.stderr.trim();
   if(run.status===1&&reason.startsWith("rejected ")&&!run.stdout.trim())
     return {status:"validator-rejected",reason:reason.slice("rejected ".length)};
   return {status:"validator-unavailable",reason:reason||run.stdout.trim()||"unexpected exit"};
 }
 const response=/^validated ((?:0|-?[1-9][0-9]*)(?: (?:0|-?[1-9][0-9]*))*)$/.exec(run.stdout.trim());
 if(!response||run.stderr.trim())return {status:"validator-unavailable",reason:"unexpected validator output"};
 const scores=response[1].split(" ");
 if(scores.length!==input.specification.floors?.length)
   return {status:"validator-unavailable",reason:"wrong number of validator scores"};
 // Return the exact image serialized for checking, not a mutable alias.
 const imageOut=JSON.parse(request).image;
 if(input.semantics==="support"){
   if(scores.some(score=>score!=="0"))return {status:"validator-unavailable",reason:"support verification has no weighted score"};
   return {status:"validated",guarantee:"all-admitted-executions",interpretation:input.interpretation,image:imageOut};
 }
 return {status:"validated",...(scores.length===1?{value:scores[0]}:{values:scores}),image:imageOut};
}

function buildValidated(input,options){
 let snapshot;
 try{
   serialized(input,null);
   snapshot=structuredClone(input);
 }catch(e){return {status:"outside-validator-profile",reason:e.message};}
 const proposal=buildChecked(snapshot);
 if(proposal.status!=="emitted")return {status:"no-proposal",compilerStatus:proposal.status,
   ...(proposal.holes?{holes:proposal.holes}:{})};
 const checked=validateEmitted(snapshot,proposal.image,options);
 return checked.status==="validated"&&proposal.deferred?{...checked,deferred:proposal.deferred}:checked;
}
export {buildValidated,validateEmitted};
