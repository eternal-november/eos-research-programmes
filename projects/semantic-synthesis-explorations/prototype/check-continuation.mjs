import assert from "node:assert/strict";
import {mkdtempSync,rmSync} from "node:fs";
import {buildChecked,checkInstalled,buildContinuation,checkContinuation} from "./verify-installed.mjs";
import {reservationWorld} from "./reservation-world.mjs";
import {openSQLite} from "./sqlite-driver.mjs";
import {advance,act,sq,budget} from "./core.mjs";
const world=reservationWorld();
world.world.stateFields={used:"int",mark:"int",open:"bool",bad:"bool"};
const fld=(name,sort)=>["field",name,sort];
const revised={procedure:budget(4,world.source.names),
 accept:["and",["eq",fld("used","int"),1],["eq",fld("mark","int"),1],
              ["not",fld("open","bool")],["not",fld("bad","bool")]],score:0,floors:["0"]};
const revision="post-cut/same-reservation/4-more";
const old=buildChecked(world);
assert.equal(checkInstalled(world,old).status,"verified-relative-to-premises");
const {source,doctrine,...base}=world;
const fresh=buildChecked({...base,specification:revised,premises:{...world.premises,mission:revision}});
assert.equal(fresh.status,"unrealizable-within-source");
const q=mkdtempSync("/tmp/ss-prefix-native-");
try {
 for(const disconnect of ["before","after"]){
  const db=openSQLite(q+"/"+disconnect,{disconnect});
  try {
   let pc=old.image.start, trace=[];
   for(let i=0;i<9;i++){
    const row=old.image.rows[pc];assert.ok(!row.done);
    const raw=db.perform(row.port), report=JSON.stringify([raw]);
    trace.push({port:row.port,report});
    if(raw==="uncertain")assert.equal(buildContinuation(world,old,trace,revised,revision).status,"unrealizable-within-source");
    const s=advance(old.image,pc,report);assert.equal(s.status,"running");pc=s.pc;
    if(row.port==="sqlite:inspect"){
      assert.equal(raw,disconnect==="before"?"absent":"recorded");
      const built=buildContinuation(world,old,trace,revised,revision);
      assert.equal(built.status,"emitted");
      assert.equal(checkContinuation(world,old,trace,revised,revision,built).status,"verified-relative-to-premises");
      assert.equal(checkInstalled({...base,specification:revised,premises:{...world.premises,mission:revision}},built).status,"stale-premises");
      const counterfeit=trace.map((item,i)=>i===trace.length-1?{...item,report:'["missing"]'}:item);
      assert.equal(checkContinuation(world,old,counterfeit,revised,revision,built).status,"incompatible-prefix");
      const other=trace.map((item,i)=>i===trace.length-1?{...item,report:JSON.stringify([raw==="absent"?"recorded":"absent"])}:item);
      assert.equal(checkContinuation(world,old,other,revised,revision,built).status,"stale-premises");
      const rebadged={...built,receipt:buildContinuation(world,old,other,revised,revision).receipt};
      assert.equal(checkContinuation(world,old,other,revised,revision,rebadged).status,"invalid-image");
      const suffix=[];let next=built.image.start;
      while(!built.image.rows[next].done){
       const port=built.image.rows[next].port; suffix.push(port);
       const event=JSON.stringify([db.perform(port)]);
       const turn=advance(built.image,next,event);assert.equal(turn.status,"running");next=turn.pc;
      }
      assert.deepEqual(suffix,raw==="absent"?["sqlite:begin","sqlite:reserve","sqlite:record","sqlite:commit"]:[]);
      assert.deepEqual({...db.durable()},{used:1,mark:1});
      assert.equal(db.open(),false);
      console.log(JSON.stringify({disconnect,trace,suffix,fresh:fresh.status}));
      break;
    }
    assert.ok(i<8);
   }
  } finally {db.close();}
 }

 // A model of the target delivers every audit one completed command later.
 // The queue lives in the target, not in the database or the replaced image.
 const lag=reservationWorld();
 lag.world.stateFields=world.world.stateFields;
 lag.source=sq(...["begin","reserve","record","commit"].map(act),budget(6,lag.source.names));
 lag.target.delivered.inspect=lag.target.delivered.inspect.map(rule=>({...rule,delay:1}));
 lag.premises={...lag.premises,mission:"original/ten-commands","target:inspect":"target/audit-next-cut"};
 const lagged=buildChecked(lag);
 assert.equal(checkInstalled(lag,lagged).status,"verified-relative-to-premises");
 for(const disconnect of ["before","after"]){
   const db=openSQLite(q+"/lag-"+disconnect,{disconnect});
   let pending=null, pc=lagged.image.start;
   const perform=port=>{
     const raw=db.perform(port);
     const current=port==="sqlite:inspect"?[]:[raw];
     const observations=pending===null?current:[pending,...current];
     pending=port==="sqlite:inspect"?raw:null;
     return JSON.stringify(observations);
   };
   const journal=[];
   try {
     for(let i=0;i<10;i++){
       const port=lagged.image.rows[pc].port;
       assert.ok(port);const report=perform(port);journal.push({port,report});
       const step=advance(lagged.image,pc,report);assert.equal(step.status,"running");pc=step.pc;
       if(port!=="sqlite:inspect"){assert.ok(i<9);continue;}
       assert.equal(report,"[]");
       const suffix=buildContinuation(lag,lagged,journal,revised,revision);
       assert.equal(suffix.status,"emitted");
       assert.equal(checkContinuation(lag,lagged,journal,revised,revision,suffix).status,"verified-relative-to-premises");
       const candidateTrace=[];let n=suffix.image.start;
       while(!suffix.image.rows[n].done){
         const command=suffix.image.rows[n].port;
         const observed=perform(command);
         candidateTrace.push({command,observed});
         const step=advance(suffix.image,n,observed);assert.equal(step.status,"running");n=step.pc;
       }
       assert.equal(candidateTrace[0].observed,JSON.stringify([disconnect==="before"?"absent":"recorded","ok"]));
       assert.ok(candidateTrace.length<=4);
       assert.equal(candidateTrace.filter(x=>x.command==="sqlite:reserve").length,disconnect==="before"?1:0);
       assert.deepEqual({...db.durable()},{used:1,mark:1});
       assert.equal(db.open(),false);
       console.log(JSON.stringify({disconnect,delayedAudit:true,firstContinuationReport:candidateTrace[0].observed,commands:candidateTrace.length}));
       break;
     }
   } finally {db.close();}
 }
} finally {rmSync(q,{force:true,recursive:true});}
