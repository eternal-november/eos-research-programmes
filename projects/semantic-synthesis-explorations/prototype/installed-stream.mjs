import {decodeRunner,runnerStream} from "./sealed-runner.mjs";
import {advance,prepareTarget} from "./core.mjs";
import {parseRat,cmp} from "./rational.mjs";
import {checkNativeLawTransport} from "./native-law-transport.mjs";
import {checkCausalTransport,checkInstalled,checkWorldRestriction} from "./verify-installed.mjs";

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
 let holds=null;
 if(artifact.receipt.worldDescription?.kind==="sampled-affine-flow"){
   const target=artifact.receipt.target;
   const commands=Object.keys(artifact.receipt.deps).filter(k=>k.startsWith("target:")).map(k=>k.slice(7));
   const binding=prepareTarget(target,commands);
   if(binding.status!=="checked")return binding;
   holds=new Map(commands.map(c=>[binding.resolved[c],target.flowInterface.holds[c]]));
 }
 const upper=guardedStream(image,proof.delivery,offers,holds);
 const world=artifact.receipt.authority?.world;
 if(!world?.runner)return upper;
 const runner=decodeRunner(world.runner,Object.keys(world.menus));
 if(runner.status!=="checked-runner")return runner;
 return runnerStream(upper,runner,artifact.receipt.target);
}
function installRestrictedStream(previous,revised,artifact){
 const proof=checkWorldRestriction(previous,revised,artifact);
 if(proof.status!=="verified-world-restriction")return proof;
 const machine=guardedStream(proof.image,proof.delivery,null);
 return {...machine,value:proof.value,retained:proof.retained};
}
function installNativeLawTransport(previous,revised,artifact){
 const proof=checkNativeLawTransport(previous,revised,artifact);
 if(proof.status!=="verified-native-law-transport")return proof;
 const stream=guardedStream(proof.image,proof.delivery,null,proof.holds);
 return {...stream,lowerBound:proof.lowerBound,law:proof.law,deliveryScope:"conservative-old-support"};
}
export function guardedStream(image,delivery,offers,holds=null){
 let frontier=delivery,steps=0,failure=null;
 const halt=status=>{failure={status,steps};return current();};
 const current=()=>{
   if(failure)return {...failure};
   if(frontier.done)return {status:"done",steps};
   const address=image.rows[frontier.pc].port;
   return offers?{status:"offer",address,events:offers.get(address).slice(),step:steps}:
     {status:"command",address,step:steps,...(holds?{hold:holds.get(address).slice()}: {})};
 };
 function receive(delivered,elapsed){
   if(failure||frontier.done)return current();
   if(!Array.isArray(delivered)||!Array.from(delivered).every(value=>typeof value==="string"))
     return halt("invalid-report");
   if(holds){
     // The driver reports elapsed hold at the same boundary as its sample.
     // This gates dispatch, not authority to move, nor does it authenticate
     // the duration or repair behavior that already left the model.
     const duration=parseRat(elapsed),[lo,hi]=holds.get(image.rows[frontier.pc].port).map(parseRat);
     if(!duration||cmp(duration,lo)<0n||cmp(duration,hi)>0n)return halt("outside-hold-contract");
   }
   const label=JSON.stringify(delivered);
   if(!Object.hasOwn(frontier.next,label))return halt("outside-contract");
   const next=frontier.next[label], turn=advance(image,frontier.pc,label);
   if(turn.status!=="running"||turn.pc!==next.pc)return halt("invalid-image");
   frontier=next;steps++;
   return current();
 }
 return {status:"ready",current,receive};
}
function installCausalTransport(reference,prior,revised,candidate,comparison){
 let args;
 try{args=structuredClone([reference,prior,revised,candidate,comparison]);}
 catch{return {status:"causal-transport-unresolved",reason:"data-only installation inputs required"};}
 const proof=checkCausalTransport(...args);
 if(proof.status!=="verified-causal-transport")return proof;
 const installed=installStream(args[2],args[3]);
 return installed.status==="ready"?{...installed,comparison:proof}:installed;
}
export {installCausalTransport,installStream,installRestrictedStream,installNativeLawTransport};
