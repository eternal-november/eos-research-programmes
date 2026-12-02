import {budget} from "./core.mjs";
const source=budget(9,["inspect","begin","reserve","record","commit"]);
const floor={done:s=>s.used===1&&s.mark===1&&!s.open&&!s.bad,score:()=>0n,floors:[0n]};
function reservationWorld({transactional=true,qualifiedAudit=true}={}){
 const uniform=(z,s,obs="ok")=>[[obs,{...z,x:s}]];
 const validate=s=>({...s,bad:s.bad||s.used!==s.mark||s.used>1});
 const dispatch=(op,z)=>{
  const s=z.x;
  if(op==="begin")return s.open?null:uniform(z,{...s,open:true,stagedUsed:s.used,stagedMark:s.mark});
  if(op==="reserve"||op==="record"){
   if(!s.open)return null;
   const d={...s,stagedUsed:s.stagedUsed+Number(op==="reserve"),stagedMark:op==="record"?1:s.stagedMark};
   return uniform(z,transactional?d:validate({...d,used:d.stagedUsed,mark:d.stagedMark}));
  }
  if(op==="inspect")return uniform(z,s,qualifiedAudit?(s.mark?"recorded":"absent"):"not-delivered");
  if(!s.open)return null;
  const before={...s,open:false}, after=validate({...before,used:s.stagedUsed,mark:s.stagedMark});
  if(!s.fault)return uniform(z,after);
  return [...uniform(z,after),...uniform(z,{...before,fault:false},"uncertain"),...uniform(z,{...after,fault:false},"uncertain")];
 };
 const names=source.names;
 const raw={begin:["ok"],reserve:["ok"],record:["ok"],commit:["ok","uncertain"],inspect:qualifiedAudit?["recorded","absent"]:["not-delivered"]};
 const delivered=Object.fromEntries(names.map(op=>[op,raw[op].map(e=>({raw:e,report:e,delay:0}))]));
 const model=transactional?"transactional":"autocommit";
 const positions=["initial","mission",...names.flatMap(op=>["world:"+op,"target:"+op])];
 return {premises:Object.fromEntries(positions.map(k=>[k,model+"/"+k+"/"+(qualifiedAudit?"with-audit":"no-audit")+"/1"])),world:{ops:Object.fromEntries(names.map(op=>[op,z=>dispatch(op,z)]))},source,initial:[{g:0,w:1n,x:{used:0,mark:0,bad:false,open:false,fault:true}}],doctrine:floor,target:{delivered,ports:names.map(op=>({op,kind:"command",address:"sqlite:"+op}))},semantics:"support",interpretation:"exact"};
}

export {reservationWorld};
