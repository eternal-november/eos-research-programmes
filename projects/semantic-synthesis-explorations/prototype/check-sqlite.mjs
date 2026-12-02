
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { advance } from "./core.mjs";
import { buildChecked,checkInstalled } from "./verify-installed.mjs";
import { reservationWorld } from "./reservation-world.mjs";
import { openSQLite } from "./sqlite-driver.mjs";

const sourceInput=reservationWorld(), built=buildChecked(sourceInput);
if(built.status!=="emitted"||checkInstalled(sourceInput,built).status!=="verified-relative-to-premises")throw Error("could not build protocol");
if(buildChecked(reservationWorld({transactional:false})).status!=="unrealizable-within-source")throw Error("weaker driver accepted");
if(buildChecked(reservationWorld({qualifiedAudit:false})).status!=="unrealizable-within-source")throw Error("blind retry accepted");
const root=mkdtempSync(join(tmpdir(),"semantic-reservation-"));
try{
 const replayed=["none","before","after"].map(fault=>{
  const device=openSQLite(join(root,fault+".db"),{disconnect:fault});
  try {
   const trace=[], image=built.image;
   let pc=image.start;
   while(!image.rows[pc].done){
    if(trace.length>=9)throw Error("controller exceeded logical budget");
    const port=image.rows[pc].port,event=device.perform(port);
    const {used,mark}=device.durable();
    if(used!==mark||used<0||used>1)throw Error("external reader saw incomplete or duplicate reservation");
    trace.push([port.slice(7),event,used,mark]);
    const next=advance(image,pc,JSON.stringify([event]));
    if(next.status!=="running")throw Error("runtime contract disagrees on "+JSON.stringify(trace));
    pc=next.pc;
   }
   const final=device.durable();
   if(final.used!==1||final.mark!==1||device.open())throw Error("reservation did not complete");
   return {fault,trace};
  } finally {device.close();}
 });
 if(replayed.map(x=>x.trace.length).join(":")!=="4:9:5")throw Error("policy did not distinguish durable outcomes");
 const weaker=openSQLite(join(root,"immediate.db"),{transactional:false});
 try{
  weaker.perform("sqlite:begin");weaker.perform("sqlite:reserve");
  const exposed=weaker.durable();
  if(exposed.used!==1||exposed.mark!==0)throw Error("independent database exposure check");
 }finally{weaker.close();}
 console.log(JSON.stringify({replayed,negative:["autocommit exposes partial state","an indiscriminate audit cannot support a safe retry"]}));
}finally{rmSync(root,{recursive:true,force:true});}
