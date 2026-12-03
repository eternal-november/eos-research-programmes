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

// Export a checked, settled support call as a local component. The caller
// supplies an interface, not a table of answers. Entry order is reconstructed
// because the lower proof deliberately qualified ordered JS field access.
function exportInvocationComponent(input,artifact,{revision,entrySorts,returnSorts,countSlot}){
 const outside=requires=>({status:"unresolved",requires});
 const call=exportInvocation(input,artifact);
 if(call.status!=="exported")return call;
 const argKeys=Object.keys(input.initial[0]), entryKeys=Object.keys(input.initial[0].x);
 const supportedSort=t=>["bool","text","int"].includes(t);
 if(typeof revision!=="string"||!revision||typeof countSlot!=="string"||!countSlot||
    !record(entrySorts)||!record(returnSorts)||Object.hasOwn(entrySorts,countSlot)||Object.hasOwn(returnSorts,countSlot)||
    Object.keys(entrySorts).length!==entryKeys.length||
    entryKeys.some(k=>!Object.hasOwn(entrySorts,k)||!supportedSort(entrySorts[k]))||
    Object.values(returnSorts).some(t=>!supportedSort(t))||
    argKeys.length!==3||
    input.initial.some(z=>z.g!==0||z.w!==1n||
     JSON.stringify(Object.keys(z))!==JSON.stringify(argKeys)||
     JSON.stringify(Object.keys(z.x))!==JSON.stringify(entryKeys)))
   return outside("one fixed, fully declared support-call entry interface");
 const matches=(v,t)=>t==="bool"?typeof v==="boolean":t==="text"?typeof v==="string":
  Number.isSafeInteger(v)&&!Object.is(v,-0);
 const returnKeys=Object.keys(returnSorts);
 for(const entry of input.initial){
   const rows=call.invoke(entry);
   if(entryKeys.some(k=>!matches(entry.x[k],entrySorts[k]))||!rows||
      rows.some(([,z])=>returnKeys.some(k=>!Object.hasOwn(z.x,k)||!matches(z.x[k],returnSorts[k]))||
       !Number.isSafeInteger(z.elapsed)||z.elapsed<0))
    return outside("checked entry or return outside declared call interface");
 }
 const measure="modeled-command-cost", contract="logical-command-cost/v1", localOperation="invoke";
 const lookup=data=>{
   const x=Object.fromEntries(entryKeys.map(k=>[k,data[k]]));
   const entry=Object.fromEntries(argKeys.map(k=>[k,({x,g:0,w:1n})[k]]));
   return call.invoke(entry);
 };
 return {status:"exported",operation:localOperation,receipt:call.receipt,provider:{
   revision,semantics:"support",read:{...entrySorts},write:{...returnSorts,[countSlot]:"int"},
   effects:{[measure]:{revision,contract,before:entryKeys.map(k=>[k]),after:[[countSlot]]}},
   run(data){
     return lookup(data)?.map(([label,z])=>({label,
      patch:Object.fromEntries([...returnKeys.map(k=>[k,z.x[k]]),[countSlot,z.elapsed]])}))??null;
   },
   analyze(request){
     if(request.measure!==measure||request.operation!==localOperation||request.contract!==contract||request.revision!==revision||
        request.before.length!==entryKeys.length||request.after.length!==1)return null;
     const data=Object.fromEntries(entryKeys.map((k,i)=>[k,request.before[i]]));
     const count=request.after[0];
     if(!lookup(data)?.some(([,z])=>z.elapsed===count))return null;
     return {operation:localOperation,measure,contract,revision,at:[...request.before,count],lo:count,hi:count};
   }
 }};
}

export {exportInvocation,exportInvocationComponent};
