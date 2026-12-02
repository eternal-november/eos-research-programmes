import {prepareTarget,advance} from "./core.mjs";
import {checkInstalled} from "./verify-installed.mjs";
import {composeTarget} from "./target.mjs";
function exportInvocation(input,artifact){
 if(input.semantics!=="support")return {status:"unresolved",requires:"scope for weighted open calls"};
 if(checkInstalled(input,artifact).status!=="verified-relative-to-premises")return {status:"unresolved",requires:"verified installed controller"};
 const prepared=composeTarget(input);
 if(prepared.status!=="checked")return prepared;
 const W=prepared.input.world,cfg=prepareTarget(input.target,Object.keys(W.ops));
 if(cfg.status!=="checked")return cfg;
 const names=Object.fromEntries(Object.entries(cfg.resolved).map(([name,port])=>[port,name]));
 const keys=Object.keys(input.initial[0].x).sort();
 const primitive=v=>v===null||typeof v==="boolean"||typeof v==="string"||(typeof v==="number"&&Number.isFinite(v)&&!Object.is(v,-0));
 const key=x=>{
   if(Object.keys(x).length!==keys.length||keys.some(k=>!Object.hasOwn(x,k)||!primitive(x[k])))return undefined;
   return JSON.stringify(keys.map(k=>x[k]));
 };
 if(input.initial.some(z=>key(z.x)===undefined))return {status:"unresolved",requires:"identifiable finite scalar entry state"};
 const allowed=new Set(input.initial.map(z=>key(z.x)));
 const image=structuredClone(artifact.image);
 function invoke(z){
  if(!allowed.has(key(z.x))||z.pending?.length)return null;
  function follow(pc,q,n){
   const row=image.rows[pc];
   if(!row||n>image.rows.length)throw Error("invalid installed image");
   if(row.done){
    if(q.pending.length)throw Error("pending effects cannot be hidden by export");
    const {pending,...final}=q;
    return [["done:"+n,{...final,elapsed:n}]];
   }
   const rows=W.ops[names[row.port]](q);
   if(!rows?.length)throw Error("disabled installed command");
   return rows.flatMap(([event,s])=>{
    const next=advance(image,pc,event);
    if(next.status!=="running")throw Error("invalid installed exit");
    return follow(next.pc,s,n+1);
   });
  }
  return follow(image.start,{...z,pending:[]},0);
 }
 try{for(const z of input.initial)invoke(z);}catch(e){return {status:"unresolved",requires:e.message};}
 return {status:"exported",invoke,program:()=>structuredClone(image),receipt:structuredClone(artifact.receipt)};
}
export {exportInvocation};
