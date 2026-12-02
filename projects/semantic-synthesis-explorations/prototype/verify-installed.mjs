
import {generate,prepareTarget} from "./core.mjs";
import {composeTarget,compileForTarget} from "./target.mjs";
import {elaborateSpecification,MissingStateValue} from "./specification.mjs";

// This records the supplied model premises. It neither certifies that the
// premises are true of a device nor authenticates a running installation.
function manifest(raw) {
 const typed=elaborateSpecification(raw);
 if(typed.status!=="checked")return typed;
 const input=typed.input;
 const reasoning=generate(input.world,input.source);
 const commands=[...new Set(reasoning.effects.map(e=>e.name))];
 const evidence=input.premises??{};
 const positions=["initial","mission",...commands.map(op=>"world:"+op),...commands.map(op=>"target:"+op)];
 const missing=positions.filter(key=>typeof evidence[key]!=="string"||!evidence[key].length);
 if(missing.length)return {status:"unresolved",holes:missing.map(position=>({requires:{sort:"identified semantic premise",position}}))};
 return {status:"checked",reasoning,received:{
   semantics:input.semantics, interpretation:input.interpretation,
   source:structuredClone(input.source), target:structuredClone(input.target),
   floors:input.doctrine.floors.map(x=>x.toString()),
   deps:Object.fromEntries(positions.map(key=>[key,evidence[key]])),
   ...(typed.assertion?{assertion:typed.assertion}:{})
 },commands,input};
}
function buildChecked(input){
 const meta=manifest(input);
 if(meta.status!=="checked")return meta;
 let built;
 try{built=compileForTarget(meta.input);}catch(e){if(e instanceof MissingStateValue)return e.result();throw e;}
 if(built.status!=="emitted")return built;
 return {status:"emitted",image:built.program,reasoning:built.reasoning,receipt:meta.received,claimed:built.plan.value.map(String)};
}
function checkInstalled(raw, candidate){
 const meta=manifest(raw);if(meta.status!=="checked")return meta;
 const input=meta.input;
 // Do not select a new policy if the installed image cannot be justified.
 if(JSON.stringify(meta.received)!==JSON.stringify(candidate.receipt))return {status:"stale-premises"};
 const view=composeTarget(input);if(view.status!=="checked")return view;
 const W=view.input.world, Z=view.input.initial, doc=input.doctrine,n=doc.floors.length;
 const ports=prepareTarget(input.target,meta.commands);
 if(ports.status!=="checked")return ports;
 const pure=(z)=>Number.isInteger(z.g)&&z.g>=0&&z.g<n&&typeof z.w==="bigint"&&z.w>=0n;
 const zero=()=>Array(n).fill(0n), image=candidate.image;
 if(!Array.isArray(image?.rows)||!Number.isInteger(image.start)||!Z.length||Z.some(z=>!pure(z)||z.w===0n))return {status:"invalid-evidence"};
 function verify(e,B,pc){
   const row=image.rows[pc];
   if(!row)return null;
   if(e.kind==="terminal"){
     if(row.done!==true||!B.every(z=>doc.done(z.x)))return null;
     const v=zero();for(const s of B)v[s.g]+=s.w*doc.score(s.x);return v;
   }
   if(e.kind==="alternatives"){
     for(const choice of e.terms){const proof=verify(choice,B,pc);if(proof!==null)return proof;}
     return null;
   }
   if(e.kind!=="event"||row.done||row.port!==ports.resolved[e.name]||!row.exits)return null;
   const cases=new Map();
   for(const z of B){
     const p=W.ops[e.name](z);
     if(!Array.isArray(p)||!p.length||p.some(([label,s])=>typeof label!=="string"||!pure(s)||s.g!==z.g))return null;
     if(input.semantics==="weighted"?p.reduce((v,[,s])=>v+s.w,0n)!==z.w:
        input.semantics!=="support"||p.some(([,s])=>s.w!==z.w))return null;
     for(const [label,s] of p){if(s.w===0n)continue;
       if(!cases.has(label))cases.set(label,[]);
       cases.get(label).push(s);
     }
   }
   if(cases.size!==Object.keys(row.exits).length)return null;
   let value=zero();
   for(const [label,states] of cases){
     if(!Object.hasOwn(row.exits,label)||!Number.isInteger(row.exits[label]))return null;
     const branch=verify(e.next,states,row.exits[label]);if(branch===null)return null;
     value=value.map((v,i)=>v+branch[i]);
   }
   return value;
 }
 let values;
 try{values=verify(meta.reasoning.root,Z,image.start);}catch(e){return e instanceof MissingStateValue?e.result():{status:"invalid-evidence"};}
 if(values===null)return {status:"invalid-image"};
 if(values.some((x,i)=>x<doc.floors[i]))return {status:"threshold-failed",value:values.map(String)};
 if(JSON.stringify(values.map(String))!==JSON.stringify(candidate.claimed))return {status:"incorrect-claim",actual:values.map(String)};
 return {status:"verified-relative-to-premises",value:values.map(String)};
}
export {buildChecked,checkInstalled};
