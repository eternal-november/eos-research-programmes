
import {solveSMTTable} from "./solve-smt2.mjs";
import assert from "node:assert/strict";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { advance } from "./core.mjs";
import { buildChecked,checkInstalled } from "./verify-installed.mjs";
import { reservationWorld } from "./reservation-world.mjs";
import { openSQLite } from "./sqlite-driver.mjs";
import {installStream} from "./installed-stream.mjs";

const plain=reservationWorld();
const sourceInput={...plain,target:{...plain.target,maxRows:6,rowSemantics:"admitted-delivery"}};
assert.equal(buildChecked(sourceInput).status,"unresolved");
assert.equal(buildChecked(sourceInput,{solveTable:()=>({status:"unknown"})}).status,"no-solver-answer");
assert.equal(buildChecked(sourceInput,{solveTable:()=>({status:"sat",values:{}})}).status,"uncertified");
const built=buildChecked(sourceInput,{solveTable:solveSMTTable});
assert.equal(built.status,"emitted");
assert.equal(built.image.rows.length,6);
assert.equal(checkInstalled(sourceInput,built).status,"verified-relative-to-premises");
const exactBudget={...sourceInput,target:{...sourceInput.target,rowSemantics:undefined}};
const exact=buildChecked(exactBudget);
assert.equal(exact.status,"no-realization-in-exact-suffix-layout");
assert.equal(exact.smallestPassingRows,10);
const exactReceipt=buildChecked({...exactBudget,target:{...exactBudget.target,maxRows:10}}).receipt;
assert.equal(checkInstalled({...exactBudget,target:{...exactBudget.target,maxRows:10}},
  {...built,receipt:exactReceipt}).status,"invalid-image");
const mutated=structuredClone(built), commit=mutated.image.rows.find(row=>row.port==="sqlite:commit");
commit.exits['["uncertain"]']=commit.exits['["ok"]'];
assert.equal(checkInstalled(sourceInput,mutated).status,"invalid-image");
const root=mkdtempSync(join(tmpdir(),"semantic-reservation-"));
try{
 const replayed=["none","before","after"].map(fault=>{
  const device=openSQLite(join(root,fault+".db"),{disconnect:fault});
  try {
   const trace=[], image=built.image, machine=installStream(sourceInput,built);
   assert.equal(machine.status,"ready");
   let pc=image.start;
   while(!image.rows[pc].done){
    if(trace.length>=9)throw Error("controller exceeded logical budget");
    const port=image.rows[pc].port;
    assert.deepEqual(machine.current(),{status:"command",address:port,step:trace.length});
    const event=device.perform(port);
    const {used,mark}=device.durable();
    if(used!==mark||used<0||used>1)throw Error("external reader saw incomplete or duplicate reservation");
    trace.push([port.slice(7),event,used,mark]);
    const next=advance(image,pc,JSON.stringify([event]));
    if(next.status!=="running")throw Error("runtime contract disagrees on "+JSON.stringify(trace));
    pc=next.pc;
    assert.equal(machine.receive([event]).status,image.rows[pc].done?"done":"command");
   }
   const final=device.durable();
   if(final.used!==1||final.mark!==1||device.open())throw Error("reservation did not complete");
   return {fault,trace};
  } finally {device.close();}
 });
 if(replayed.map(x=>x.trace.length).join(":")!=="4:9:5")throw Error("policy did not distinguish durable outcomes");

 const replay=openSQLite(join(root,"out-of-context.db"),{disconnect:"before"});
 try{
   const guarded=installStream(sourceInput,built);
   assert.equal(guarded.status,"ready");
   let pc=built.image.start, commits=0;
   while(guarded.current().status==="command"){
     const {address,step}=guarded.current();
     assert.ok(step<9);
     const actual=replay.perform(address);
     if(address==="sqlite:commit"&&++commits===2){
       assert.equal(actual,"ok");
       assert.equal(advance(built.image,pc,JSON.stringify(["uncertain"])).status,"running");
       const failed=guarded.receive(["uncertain"]);
       assert.deepEqual(failed,{status:"outside-contract",steps:8});
       assert.deepEqual(guarded.current(),failed);
       assert.deepEqual(guarded.receive(["ok"]),failed);
       assert.deepEqual({...replay.durable()},{used:1,mark:1});
       break;
     }
     const next=advance(built.image,pc,JSON.stringify([actual]));
     assert.equal(next.status,"running");pc=next.pc;
     assert.equal(guarded.receive([actual]).status,"command");
   }
   assert.equal(commits,2);
 }finally{replay.close();}

 console.log(JSON.stringify({rows:built.image.rows.length,strictExactSuffix:exact.smallestPassingRows,
   crossContextReport:"refused on second commit",
   observedCommands:replayed.map(x=>x.trace.length),mutated:"rejected",...built.metrics}));
}finally{rmSync(root,{recursive:true,force:true});}
