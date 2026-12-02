import {checkInstalled} from "./verify-installed.mjs";

// This interface is an exact finite call table, not a live query of a model
// that may have changed since verification. Qualify every entry argument.
const scalar=v=>v===null||typeof v==="boolean"||typeof v==="string"||
 (typeof v==="number"&&Number.isFinite(v)&&!Object.is(v,-0));
function record(x){
 if(!x||Object.getPrototypeOf(x)!==Object.prototype)return null;
 const keys=Reflect.ownKeys(x);
 if(keys.some(k=>typeof k!=="string"))return null;
 if(keys.some(k=>{const d=Object.getOwnPropertyDescriptor(x,k);return !d.enumerable||!Object.hasOwn(d,"value");}))return null;
 return keys;
}
function entryKey(z){
 const args=record(z);
 if(!args||!["x","g","w"].every(k=>Object.hasOwn(z,k))||
    args.some(k=>!["x","g","w","pending"].includes(k))||
    (Object.hasOwn(z,"pending")&&(args.at(-1)!=="pending"||!Array.isArray(z.pending)||z.pending.length!==0))||
    !Number.isSafeInteger(z.g)||Object.is(z.g,-0)||typeof z.w!=="bigint")return undefined;
 const keys=record(z.x);
 if(!keys||keys.some(k=>!scalar(z.x[k])))return undefined;
 // Preserve the observable order of enumerable fields used by JS primitives.
 return JSON.stringify([args.filter(k=>k!=="pending"),z.g,String(z.w),keys.map(k=>[k,z.x[k]])]);
}
function exportInvocation(input,artifact){
 if(input.semantics!=="support")return {status:"unresolved",requires:"scope for weighted open calls"};
 const keys=input.initial.map(entryKey);
 if(!keys.length||keys.includes(undefined)||new Set(keys).size!==keys.length)return {status:"unresolved",requires:"qualified finite scalar entry witness"};
 const sealed=structuredClone({image:artifact.image,receipt:artifact.receipt,claimed:artifact.claimed});
 const proof=checkInstalled(input,sealed,{captureCalls:true});
 if(proof.status!=="verified-relative-to-premises")return {status:"unresolved",requires:"verified installed controller",verification:proof.status};
 const table=new Map();
 for(const {entry,steps,state} of proof.calls){
   const {pending,...final}=state;
   if(!Array.isArray(pending)||pending.length)return {status:"unresolved",requires:"no queued events at call return"};
   const key=keys[entry];
   if(!table.has(key))table.set(key,[]);
   table.get(key).push(["done:"+steps,{...final,elapsed:steps}]);
 }
 if(keys.some(key=>!table.get(key)?.length))return {status:"unresolved",requires:"complete checked call table"};
 return {status:"exported",invoke:z=>{
    const rows=table.get(entryKey(z));return rows?structuredClone(rows):null;
 },program:()=>structuredClone(sealed.image),receipt:structuredClone(sealed.receipt)};
}
export {exportInvocation};
