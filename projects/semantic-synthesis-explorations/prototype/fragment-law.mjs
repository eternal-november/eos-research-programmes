import {checkInstalled} from "./verify-installed.mjs";

// A finite fragment evaluated by the original installed-image checker.
// Keep entry-specific mass, the delivered protocol and residual native
// state together. Consumers must supply the law for any coarser exit view.
// A model-certified terminal cut is not automatically a settled call.
function deriveInstalledFragment(input,artifact){
 const semantics=input?.semantics;
 if(input?.worldDescription?.kind==="sampled-affine-flow")
   return {status:"unresolved",requires:"fragment law preserving the sampled hold protocol"};
 if(Object.hasOwn(input?.worldDescription??{},"parameterContext"))return {status:"unresolved",requires:"open-call law qualified by persistent model context"};
 if(Object.hasOwn(input?.target??{},"eventProtocol"))return {status:"unresolved",requires:"fragment law preserving offer authority"};
 if(!["support","weighted"].includes(semantics))
   return {status:"unresolved",requires:"finite fragment interpretation"};
 let initial,sealed;
 try{
   initial=structuredClone(input.initial);
   sealed=structuredClone({image:artifact.image,receipt:artifact.receipt,claimed:artifact.claimed});
 }catch{return {status:"invalid-artifact"};}
 if(!Array.isArray(initial)||!initial.length||initial.some(z=>typeof z?.w!=="bigint"||z.w<=0n))
   return {status:"invalid-entry-population"};
 const proof=checkInstalled({...input,initial},sealed,{captureProtocol:true});
 if(proof.status!=="verified-relative-to-premises")
   return {status:"unresolved",requires:"verified installed fragment",verification:proof.status};
 if(sealed.receipt.projection)return {status:"unresolved",requires:"fragment law preserving the omitted fields or an explicitly projected return"};
 const exits=initial.map(()=>[]);
 const total=initial.map(()=>0n);
 for(const {entry,steps,state,protocol} of proof.calls){
   if(!Number.isSafeInteger(entry)||!Object.hasOwn(initial,entry)||!Array.isArray(protocol)||
      protocol.length!==steps||typeof state?.w!=="bigint"||state.w<=0n||
      state.g!==initial[entry].g||
      (semantics==="support"&&state.w!==initial[entry].w))
     return {status:"invalid-fragment-evidence"};
   exits[entry].push({kind:"terminal-cut",state,steps,protocol,
     ...(semantics==="weighted"?{mass:{n:state.w,d:initial[entry].w}}:{})});
   total[entry]+=state.w;
 }
 if(exits.some((rows,i)=>!rows.length||semantics==="weighted"&&total[i]!==initial[i].w))
   return {status:"invalid-fragment-evidence"};
 return {status:"derived",semantics,interpretation:input.interpretation,
   initial:()=>structuredClone(initial),
   exits:index=>Object.hasOwn(exits,index)&&Number.isSafeInteger(index)?structuredClone(exits[index]):null,
   program:()=>structuredClone(sealed.image),receipt:()=>structuredClone(sealed.receipt),
   claimed:()=>structuredClone(sealed.claimed)};
}
export {deriveInstalledFragment};
