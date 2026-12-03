import assert from "node:assert/strict";
import {mkdtempSync,rmSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {advance,budget} from "./core.mjs";
import {buildChecked,checkInstalled} from "./verify-installed.mjs";
import {validateEmitted} from "./validated-build.mjs";
import {solveSMTTable} from "./solve-smt2.mjs";
import {reservationWorld} from "./reservation-world.mjs";
import {openSQLite} from "./sqlite-driver.mjs";

const {source,doctrine,world,...runtime}=reservationWorld();
const used=["field","used","int"], mark=["field","mark","int"], open=["field","open","bool"];
const stable={...runtime,world:{...world,stateFields:{used:"int",mark:"int",open:"bool"}}};
const authored=(count,responses)=>({...stable,
 specification:{procedure:budget(count,source.names),accept:["and",["eq",used,1],["eq",mark,1],["not",open]],
   invariant:["and",["eq",used,mark],["le",used,1]],
   score:0,floors:["0"],...(responses?{responses}:{})},
 premises:{...stable.premises,mission:"reserve/"+count+(responses?"/audited":"")}
});
const response={after:"commit",thenDelivered:"recorded"}, required=[response];
const prior=buildChecked(authored(9));
assert.equal(prior.status,"emitted");
assert.equal(buildChecked(authored(9,required)).status,"unrealizable-within-source");
const input=authored(10,required), tested=buildChecked(input);
assert.equal(tested.status,"emitted");assert.deepEqual(tested.reasoning.traceObligations,required);
assert.equal(checkInstalled(input,tested).status,"verified-relative-to-premises");
assert.equal(checkInstalled(input,{...prior,receipt:tested.receipt}).status,"invalid-image");
assert.match(validateEmitted(input,tested.image).reason,/response clauses/);
// A commit's own "ok" does not clear the debt that commit creates.
assert.equal(buildChecked(authored(10,[{...response,thenDelivered:"ok"}])).status,"unrealizable-within-source");
const delayed=structuredClone(input.target);
delayed.delivered.inspect=delayed.delivered.inspect.map(r=>r.report==="recorded"?{...r,delay:1}:r);
assert.equal(buildChecked({...input,target:delayed}).status,"unrealizable-within-source");
assert.equal(buildChecked(authored(10,[{...response,thenDelivered:"never"}])).status,"unresolved");
assert.equal(buildChecked(authored(10,[{...response,after:"unknown"}])).status,"invalid-specification");

const variants=[{candidate:tested,label:"backward"}];
if(process.argv.includes("--bounded-table")){
 const bounded={...input,target:{...input.target,maxRows:6,rowSemantics:"admitted-delivery"}};
 const table=buildChecked(bounded,{solveTable:solveSMTTable});
 assert.equal(table.status,"emitted");
 assert.equal(checkInstalled(bounded,table).status,"verified-relative-to-premises");
 variants.push({candidate:table,label:"row constraints"});
}
const root=mkdtempSync(join(tmpdir(),"response-audit-"));
try {
 for(const {candidate,label} of variants){
   const checks=[];
   for(const disconnect of ["none","before","after"]){
     const device=openSQLite(join(root,label+"-"+disconnect),{disconnect});
     try {
       let pc=candidate.image.start;
       const trace=[];
       while(!candidate.image.rows[pc].done){
         assert.ok(trace.length<10);
         const {port}=candidate.image.rows[pc];
         const report=device.perform(port);
         trace.push({port,report});
         const step=advance(candidate.image,pc,JSON.stringify([report]));
         assert.equal(step.status,"running");pc=step.pc;
       }
       // Independent trace semantics, not the generated monitor.
       assert.ok(trace.some(x=>x.port==="sqlite:commit"));
       assert.ok(trace.every((step,i)=>step.port!=="sqlite:commit"||
         trace.slice(i+1).some(x=>x.report==="recorded")));
       assert.deepEqual({...device.durable()},{used:1,mark:1});
       assert.equal(device.open(),false);
       checks.push({disconnect,commands:trace.length});
     }finally{device.close();}
   }
   console.log(JSON.stringify({reasoning:label,checks}));
 }
}finally{rmSync(root,{recursive:true,force:true});}
