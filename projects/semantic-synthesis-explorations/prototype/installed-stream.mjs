import {advance} from "./core.mjs";
import {checkInstalled} from "./verify-installed.mjs";

// This is a host-side guard, outside any target instruction-row budget.
// Rechecking the original model yields the admitted report tree of this
// particular image. Keep it private to the stream; it is neither a sensor
// nor proof that a supplied report came from a real device.
function installStream(input,candidate){
 let artifact;
 try{artifact=structuredClone({image:candidate.image,receipt:candidate.receipt,claimed:candidate.claimed});}
 catch{return {status:"invalid-artifact"};}
 const {image}=artifact;
 const proof=checkInstalled(input,artifact,{captureDelivery:true,diagnose:true});
 if(proof.status!=="verified-relative-to-premises")return proof;
 const offers=Object.hasOwn(input.target??{},"eventProtocol")?
   new Map(input.target.ports.map(p=>[p.address,p.events.slice()])):null;
 let frontier=proof.delivery, steps=0, failure=null;
 const halt=status=>{failure={status,steps};return current();};
 const current=()=>{
   if(failure)return {...failure};
   if(frontier.done)return {status:"done",steps};
   const address=image.rows[frontier.pc].port;
   return offers?{status:"offer",address,events:offers.get(address).slice(),step:steps}:
     {status:"command",address,step:steps};
 };
 function receive(delivered){
   if(failure||frontier.done)return current();
   if(!Array.isArray(delivered)||!Array.from(delivered).every(value=>typeof value==="string"))
     return halt("invalid-report");
   const label=JSON.stringify(delivered);
   if(!Object.hasOwn(frontier.next,label))return halt("outside-contract");
   const next=frontier.next[label], turn=advance(image,frontier.pc,label);
   if(turn.status!=="running"||turn.pc!==next.pc)return halt("invalid-image");
   frontier=next;steps++;
   return current();
 }
 return {status:"ready",current,receive};
}
export {installStream};
