import assert from "node:assert/strict";
import {mkdtempSync,rmSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {advance,act,sq,budget} from "./core.mjs";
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
const failure=checkInstalled(input,{...prior,receipt:tested.receipt},{diagnose:true});
assert.equal(failure.status,"invalid-image");
assert.equal(failure.diagnostic?.classification,"admitted-execution");
assert.equal(failure.diagnostic.reason,"stopped-with-outstanding-response");
assert.deepEqual(failure.diagnostic.owed,required);
assert.equal(failure.diagnostic.trace.length,4);
assert.equal(checkInstalled(input,tested,{diagnose:true}).diagnostic,undefined);
assert.match(validateEmitted(input,tested.image).reason,/response clauses/);
// A commit's own "ok" does not clear the debt that commit creates.
assert.equal(buildChecked(authored(10,[{...response,thenDelivered:"ok"}])).status,"unrealizable-within-source");
const delayed=structuredClone(input.target);
delayed.delivered.inspect=delayed.delivered.inspect.map(r=>r.report==="recorded"?{...r,delay:1}:r);
assert.equal(buildChecked({...input,target:delayed}).status,"unrealizable-within-source");
assert.equal(buildChecked(authored(10,[{...response,thenDelivered:"never"}])).status,"unresolved");
assert.equal(buildChecked(authored(10,[{...response,after:"unknown"}])).status,"invalid-specification");

const variedTarget=structuredClone(input.target);
variedTarget.delivered.inspect=variedTarget.delivered.inspect.map(r=>({...r,delay:[0,1]}));
assert.equal(buildChecked({...input,target:variedTarget}).status,"unrealizable-within-source");
const wider=authored(11,required);
wider.specification.procedure=sq(...["begin","reserve","record","commit"].map(act),budget(7,source.names));
const variable={...wider,target:variedTarget};
const fixedAtEleven=buildChecked(wider), varied=buildChecked(variable);
assert.equal(fixedAtEleven.status,"emitted");
assert.equal(varied.status,"emitted");
assert.equal(checkInstalled(variable,varied).status,"verified-relative-to-premises");
assert.equal(checkInstalled(variable,{...fixedAtEleven,receipt:varied.receipt}).status,"invalid-image");
const unweightedOnly=buildChecked({...variable,semantics:"weighted"});
assert.equal(unweightedOnly.holes?.[0]?.requires.sort,"weighted target delivery law");
assert.match(validateEmitted(variable,varied.image).reason,/fixed target delivery delays/);

const variants=[{candidate:tested,label:"backward",limit:10},
  {candidate:varied,label:"backward with variable delivery",limit:11,variableDelay:true}];
if(process.argv.includes("--bounded-table")){
 const bounded={...input,target:{...input.target,maxRows:6,rowSemantics:"admitted-delivery"}};
 const table=buildChecked(bounded,{solveTable:solveSMTTable});
 assert.equal(table.status,"emitted");
 assert.equal(checkInstalled(bounded,table).status,"verified-relative-to-premises");
 variants.push({candidate:table,label:"row constraints",limit:10});
 const variedBounded={...variable,target:{...variable.target,maxRows:8,rowSemantics:"admitted-delivery"}};
 const variedTable=buildChecked(variedBounded,{solveTable:solveSMTTable});
 assert.equal(variedTable.status,"emitted",JSON.stringify(variedTable));
 assert.equal(checkInstalled(variedBounded,variedTable).status,"verified-relative-to-premises");
 variants.push({candidate:variedTable,label:"row constraints with variable delivery",limit:11,variableDelay:true});
 // Do not prescribe the first transaction: quotient the whole derived
 // problem, including the choices that were previously left to the author.
 const openSource={...authored(11,required),target:{...variedTarget,maxRows:7,rowSemantics:"admitted-delivery"}};
 const quotient=buildChecked(openSource,{solveTable:solveSMTTable,quotientContexts:true});
 assert.equal(quotient.status,"emitted",JSON.stringify(quotient));
 assert.ok(quotient.metrics.contexts<quotient.metrics.originalContexts);
 assert.equal(checkInstalled(openSource,quotient).status,"verified-relative-to-premises");
 variants.push({candidate:quotient,label:"quotiented open source",limit:11,variableDelay:true,metrics:quotient.metrics});
}
const root=mkdtempSync(join(tmpdir(),"response-audit-"));
try {
 const witnessDevice=openSQLite(join(root,"rejected-image-witness"),{disconnect:"none"});
 try{
   let pc=prior.image.start;
   for(const step of failure.diagnostic.trace){
     assert.equal(prior.image.rows[pc].port,step.port);
     assert.equal(JSON.stringify([witnessDevice.perform(step.port)]),step.report);
     const next=advance(prior.image,pc,step.report);
     assert.equal(next.status,"running");pc=next.pc;
   }
   assert.equal(prior.image.rows[pc].done,true);
   assert.deepEqual({...witnessDevice.durable()},{used:1,mark:1});
   assert.equal(failure.diagnostic.trace.some(step=>JSON.parse(step.report).includes("recorded")),false);
 }finally{witnessDevice.close();}
 console.log(JSON.stringify({reproducedRejection:failure.diagnostic}));
 for(const [index,{candidate,label,limit,variableDelay,metrics}] of variants.entries()){
   const checks=[];
   for(const disconnect of ["none","before","after"]){
     // Re-execute a real database from its initial state for each branch
     // of the independent channel's delay choices. Never simulate SQLite.
     const pendingRuns=[[]], lengths=[], observedDelays=new Set();
     const pendingKinds=new Set();
     let ran=0;
     for(let j=0;j<pendingRuns.length;j++){
       const delays=pendingRuns[j], dbPath=join(root,index+"-"+disconnect+"-"+j);
       const device=openSQLite(dbPath,{disconnect});
       try {
         let pc=candidate.image.start, deferred=null, choices=0, branched=false;
         const trace=[];
         while(!candidate.image.rows[pc].done){
           assert.ok(trace.length<limit);
           const {port}=candidate.image.rows[pc];
           const report=device.perform(port);
           const isAudit=variableDelay&&port==="sqlite:inspect";
           if(isAudit&&choices===delays.length){
             pendingRuns.push([...delays,0],[...delays,1]);branched=true;break;
           }
           const lag=isAudit?delays[choices++]:0;
           const delivered=deferred===null?[]:[deferred];
           if(lag===0)delivered.push(report);
           deferred=lag===0?null:report;
           if(isAudit&&lag===1&&delivered.length===0)pendingKinds.add(report);
           trace.push({port,delivered});
           const step=advance(candidate.image,pc,JSON.stringify(delivered));
           assert.equal(step.status,"running");pc=step.pc;
         }
         if(branched)continue;
         assert.ok(trace.some(x=>x.port==="sqlite:commit"));
         assert.ok(trace.every((step,i)=>step.port!=="sqlite:commit"||
           trace.slice(i+1).some(x=>x.delivered.includes("recorded"))));
         assert.deepEqual({...device.durable()},{used:1,mark:1});
         assert.equal(device.open(),false);
         ran++;lengths.push(trace.length);observedDelays.add(delays.join(""));
       }finally{device.close();}
     }
     checks.push({disconnect,executions:ran,min:Math.min(...lengths),max:Math.max(...lengths),
       ...(variableDelay?{mixed:[...observedDelays].some(seq=>seq.includes("0")&&seq.includes("1")),
          auditAbsentWhenPending:[...pendingKinds].includes("absent"),
          auditRecordedWhenPending:[...pendingKinds].includes("recorded")}: {})});
   }
   if(variableDelay){
     assert.ok(checks.some(c=>c.mixed));
     assert.ok(checks.some(c=>c.auditAbsentWhenPending)&&checks.some(c=>c.auditRecordedWhenPending));
   } else assert.deepEqual(checks.map(x=>x.max),[5,10,5]);
   console.log(JSON.stringify({reasoning:label,rows:candidate.image.rows.length,checks,...(metrics?{metrics}:{})}));
 }
}finally{rmSync(root,{recursive:true,force:true});}
