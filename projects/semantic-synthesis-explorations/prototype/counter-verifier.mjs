import {integer,both,not,some,counterOracle} from "./counter-smt.mjs";
import {readCounterGame,checkCounterPremises} from "./counter-world.mjs";

const record=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
const exact=(x,ks)=>record(x)&&Object.keys(x).length===ks.length&&ks.every(k=>Object.hasOwn(x,k));
const need=(f,s)=>{if(!f)throw Error(s);};
const numbers=p=>p.map(integer);
const indices=xs=>Array.isArray(xs)&&xs.every(k=>Number.isSafeInteger(k)&&k>=0);
function receiver(rows,names,range){
 need(Array.isArray(rows)&&rows.length<=names.length,"invalid report table");
 const map=new Map();
 for(const e of rows){
   need(Array.isArray(e)&&e.length===2&&names.includes(e[0])&&
     !map.has(e[0])&&Number.isSafeInteger(e[1])&&e[1]>=0&&e[1]<range,"invalid report binding");
   map.set(...e);
 }
 return map;
}
function decodeCounterImage(m,image){
 need(exact(image,["kind","initial","rows"])&&image.kind==="presburger-counter-image/v1"&&
    Array.isArray(image.rows)&&image.rows.length>0&&image.rows.length<=4096,"invalid counter controller");
 const initial=receiver(image.initial,m.initialReports,image.rows.length);
 const rows=Array.from(image.rows,r=>{
   need(exact(r,["region","command","reports"])&&Array.isArray(r.region)&&r.region.length<=512&&
     m.ports.has(r.command),"invalid counter controller row");
   return {region:r.region.map(m.point),command:r.command,reports:receiver(r.reports,m.reports,image.rows.length)};
 });
 return {initial,rows};
}
function checkCounterImage(job,image){
 try{
   const m=readCounterGame(job),query=counterOracle(1800);
   const premise=checkCounterPremises(m,query);
   if(premise.status!=="checked-counter-premises")return premise;
   const {initial,rows}=decodeCounterImage(m,image);
   const x=m.coordinates("x"),y=m.coordinates("y");
   const any=(xs,F)=>query(some(xs,F))!==null;
   // Independently reconstruct interpretation of the emitted image. No
   // assumptions about how the synthesis basis or this table was found.
   const region=(i,z)=>i===undefined?"false":both(m.domain(z),...rows[i].region.map(p=>not(m.precedes(numbers(p),z))));
   const reject=(reason,data)=>({status:"counter-image-rejected",reason,...data});
   for(const r of m.initialReports){
     if(any(x,both(m.initial(r,x),not(region(initial.get(r),x)))))
       return reject("initial report lacks a containing region",{report:r});
   }
   for(const [i,row] of rows.entries()){
     const current=region(i,x);
     if(any(x,both(current,m.bad(x))))return reject("unsafe region",{row:i});
     if(any(x,both(current,not(m.enabled(row.command,x)))))return reject("command disabled on a compatible state",{row:i});
     for(const report of m.reports){
       if(any([...x,...y],both(current,m.edge(row.command,report,x,y),not(region(row.reports.get(report),y)))))
         return reject("delivered report has an uncovered successor",{row:i,report});
     }
   }
   return {status:"verified-counter-image",rows:rows.length};
 }catch(e){return {status:"unresolved-counter-verification",reason:e.message};}
}
function checkCounterObstruction(job,loss){
 try{
   const m=readCounterGame(job),query=counterOracle(1800),p=checkCounterPremises(m,query);
   if(p.status!=="checked-counter-premises")return p;
   need(exact(loss,["status","report","entry","certificates"])&&loss.status==="counter-obstruction"&&
     m.initialReports.includes(loss.report)&&indices([loss.entry])&&Array.isArray(loss.certificates)&&
      loss.certificates.length>0&&loss.certificates.length<=4096,"invalid finite loss proof");
   const y=m.coordinates("y"),proved=new Map(),sat=p=>query(p)!==null;
   for(const node of loss.certificates){
     need(exact(node,["id","points","why"])&&indices([node.id])&&!proved.has(node.id)&&
       Array.isArray(node.points)&&node.points.length>0&&node.points.length<=256,"invalid loss step");
     const states=node.points.map(m.point).map(numbers);
     if(node.why===null){
       if(!states.some(x=>sat(m.bad(x))))return {status:"counter-obstruction-rejected",at:node.id};
     }else{
       need(Array.isArray(node.why)&&node.why.length===m.commands.length&&
         new Set(node.why.map(x=>x?.command)).size===m.commands.length,"one proof per command required");
       for(const entry of node.why){
         const a=entry.command;
         need(m.commands.includes(a),"unknown command in loss proof");
         if(states.some(x=>sat(not(m.enabled(a,x)))))continue;
         const past=proved.get(entry.ref);
         if(!past||!m.reports.includes(entry.report)||
            !past.every(g=>states.some(x=>sat(some(y,both(m.edge(a,entry.report,x,y),m.precedes(g,y)))))))
           return {status:"counter-obstruction-rejected",at:node.id,command:a};
       }
     }
     proved.set(node.id,states);
   }
   const root=proved.get(loss.entry);
   if(!root||!root.every(g=>sat(some(y,both(m.initial(loss.report,y),m.precedes(g,y))))))
     return {status:"counter-obstruction-rejected",reason:"initial belief does not cover obstruction"};
   return {status:"verified-counter-obstruction",steps:proved.size};
 }catch(e){return {status:"unresolved-counter-verification",reason:e.message};}
}
function installCounterImage(raw,candidate){
 let job,image;
 try{job=structuredClone(raw);image=structuredClone(candidate);}catch{return {status:"invalid-counter-installation"};}
 const proof=checkCounterImage(job,image);
 if(proof.status!=="verified-counter-image")return proof;
 const m=readCounterGame(job),{initial,rows}=decodeCounterImage(m,image);
 let pc=null,stopped=false;
 return {status:"ready",
   current:()=>stopped?{status:"outside-counter-contract"}:pc===null?{status:"awaiting-initial-report"}:
    {status:"command",address:m.ports.get(rows[pc].command)},
   receive(r){
     const n=pc===null?initial.get(r):rows[pc].reports.get(r);
     if(stopped||n===undefined){stopped=true;return {status:"outside-counter-contract"};}
     pc=n;return {status:"command",address:m.ports.get(rows[pc].command)};
   }};
}
export {decodeCounterImage,checkCounterImage,checkCounterObstruction,installCounterImage};
