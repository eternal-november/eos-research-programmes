import assert from "node:assert/strict";
import {spawnSync} from "node:child_process";
import {mkdtempSync,rmSync,writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {fileURLToPath} from "node:url";
import {compileHybrid} from "./compiler.mjs";
import {issueNative,nativeInitial,runHybrid,stepNative,verifyHybrid} from "./native.mjs";
import {digest,source,stable} from "./source.mjs";

// Algebraic conformance generators: parameterized race supports, no plant
// identity or claimed empirical workload. The laws supplied are velocities,
// closed halfspaces and resets, not a graph or a ready-made recovery policy.
const zeroReset={rows:[["0","0"],["0","0"]],bias:["0","0"]};
const half=(a,b)=>({a,b});
const hit=(b,to,report,dwell="0")=>({a:["1","0"],b,dwell,to,reset:zeroReset,report});
const mode=(velocity,instantRank,edges=[])=>({velocity,instantRank,edges});
const op=(from,to)=>({from:[from],require:[],to,reset:zeroReset,report:"settled"});
const deliverFirst=["guard","deliver","fire","commit"];
const expireFirst=["guard","fire","deliver","commit"];

function sourceFamily({warning=["3/4"],order=[deliverFirst],silentVelocity=["1","0"],qDwell="0",
  alarm=null,clock="exact",dispatchLag=["1/8","1/4"],first="1"}={}) {
  return {format:"interruptible-affine-race-v0",
    plant:{
      initial:[{mode:"P",x:["0","0"]},{mode:"P",x:["-2","0"]}],
      modes:{
        P:mode(["1","0"],3,[hit(first,"Q","warning")]),
        Q:mode(silentVelocity,2,[hit("1/4","R",null,qDwell)]),
        R:mode(["1","0"],1,[hit("7/8","T","phase")]),
        T:mode(["0","0"],0),
        U:mode(["0","0"],0),
      },
      operations:{a:op("P","U"),b:op("T","U")},
    },
    target:{
      arm:["a"],dispatch:["b"],delays:["3/2","2","5/2"],operations:{a:dispatchLag,b:dispatchLag},
      reportRoutes:{warning,phase:["0"],settled:["0"],expiry:["0"]},alarmReport:alarm,
      orders:order,clock,
    },
    specification:{deadline:"5/2",invariant:[half(["1","0"],"-2"),half(["-1","0"],"-2"),
      half(["0","1"],"-1/8"),half(["0","-1"],"-1/8")],goal:{modes:["U"],predicates:[]}},
  };
}
const requireStatus=(x,status)=>assert.equal(x.status,status,JSON.stringify(x));
const changed=(j,p)=>({...j,target:{...j.target,...p}});
const checked=(j,img)=>verifyHybrid(j,{...img,job:digest(j)});
const job=sourceFamily();
const result=compileHybrid(job);
requireStatus(result,"compiled");
assert.deepEqual(result.image.rows[result.image.initial].act,["arm","a","2"]);
requireStatus(verifyHybrid(job,JSON.parse(JSON.stringify(result.image))),"verified");
requireStatus(runHybrid(job,result.image,{schedule:[0]}),"completed");
const early=runHybrid(job,result.image,{schedule:[0]}), late=runHybrid(job,result.image,{schedule:[1,1]});
requireStatus(late,"completed");
assert.deepEqual(early.trace.filter(x=>["arm","cancel","dispatch","commit"].includes(x.kind))
  .map(({kind,op,time})=>[kind,op??null,time]),[
    ["arm","a","0"],["cancel",null,"7/4"],["dispatch","b","17/8"],["commit","b","9/4"],
  ]);
assert(!early.trace.some(e=>e.kind==="fire"));
assert(early.trace.some(e=>e.kind==="guard"&&e.to==="R"&&e.time==="5/4"));
assert(!early.trace.some(e=>e.kind==="deliver"&&e.time==="5/4"));
assert.deepEqual(late.trace.filter(x=>["arm","fire","commit"].includes(x.kind))
  .map(({kind,op,time})=>[kind,op,time]),[
    ["arm","a","0"],["fire","a","2"],["commit","a","9/4"],
  ]);
assert(!late.trace.some(e=>e.kind==="cancel"));

const priorityGood=sourceFamily({warning:["1"],alarm:"expiry"});
const priorityBad=sourceFamily({warning:["1"],alarm:"expiry",order:[expireFirst]});
const priorityBoth=sourceFamily({warning:["1"],alarm:"expiry",order:[expireFirst,deliverFirst]});
const gt=compileHybrid(priorityGood);
requireStatus(gt,"compiled");
assert(runHybrid(priorityGood,gt.image).trace.some(e=>e.time==="2"&&e.kind==="cancel"&&e.effect==="timer-removed"));
for(const j of [priorityBad,priorityBoth]){
  requireStatus(compileHybrid(j),"no-policy-in-exact-profile");
  const rebound=checked(j,gt.image);
  requireStatus(rebound,"rejected");
  assert(rebound.trace.some(e=>e.kind==="fire"&&e.time==="2"));
  requireStatus(runHybrid(j,{...gt.image,job:digest(j)}),"refused-before-dispatch");
}
const lateTruth=sourceFamily({warning:["9/8"]});
requireStatus(compileHybrid(lateTruth),"no-policy-in-exact-profile");
requireStatus(compileHybrid(sourceFamily({warning:["3/4",null]})),"no-policy-in-exact-profile");

const unsafe=sourceFamily({silentVelocity:["1","1"]});
const badFlow=checked(unsafe,result.image);
requireStatus(badFlow,"rejected");
assert.equal(badFlow.trace.at(-1).kind,"flow");
assert.equal(badFlow.trace.at(-1).time,"5/4");
requireStatus(compileHybrid(unsafe),"no-policy-in-exact-profile");

// Dormant batches do not hide a zero-time unsafe reset, and a positive residence
// condition affects the true root rather than counting private scheduler turns.
const resetBreak=structuredClone(sourceFamily());
resetBreak.plant.modes.Q.edges[0].reset.bias[1]="1";
assert.equal(checked(resetBreak,result.image).trace.at(-1).reason,"invariant violated by event reset");
const dwell=sourceFamily({qDwell:"3/8"});
const gd=compileHybrid(dwell);
requireStatus(gd,"compiled");
assert(runHybrid(dwell,gd.image).trace.some(e=>e.kind==="guard"&&e.to==="R"&&e.time==="11/8"));

const forged=structuredClone(result.image);
const branch=Object.keys(forged.rows[0].on).find(x=>x.includes("warning"));
assert(branch);
delete forged.rows[0].on[branch];
requireStatus(verifyHybrid(job,forged),"rejected");
assert.equal(verifyHybrid(job,forged).reason,"no emitted branch for actually delivered report");
const invented=structuredClone(result.image);
invented.rows[0].on[JSON.stringify(["report","guard", "5/4"])]=0;
requireStatus(verifyHybrid(job,invented),"rejected");
requireStatus(compileHybrid(job,{budget:1}),"unresolved");
requireStatus(compileHybrid(job,{checkBudget:1}),"candidate-not-certified");
requireStatus(verifyHybrid(job,result.image,{budget:1}),"unresolved");
requireStatus(compileHybrid(changed(job,{orders:[["guard"]]})),"invalid-source");
const badRank=sourceFamily();
badRank.plant.modes.Q.edges[0].to="Q";
requireStatus(compileHybrid(badRank),"unsupported");

// Small independent perfect-recall oracle over native frames. Unlike the
// production solver it does not build/subset-index a graph or use its prefix
// memoization, and evaluates the original event rules. All allowed initial
// alternatives, native scheduling ties, latency outcomes and packet losses are
// quantified. It is intentionally only a comparison on structural conformance
// families, not a second production solver or a performance benchmark.
function nativeOracle(job) {
  const j=source(job);
  function win(xs) {
    return j.actions.some(action=>{
      const next=new Map(), todo=xs.flatMap(x=>issueNative(j,x,action));
      for(let i=0;i<todo.length;i++) {
        const o=todo[i];
        if(o.reason)return false;
        if(o.complete)continue;
        if(o.view===undefined)todo.push(...stepNative(j,o.frame));
        else {
          if(!next.has(o.view))next.set(o.view,new Map());
          next.get(o.view).set(stable(o.frame),o.frame);
        }
      }
      return [...next.values()].every(s=>win([...s.values()]));
    });
  }
  return win(nativeInitial(j));
}
let comparisons=0;
for(const warning of [["1/2"],["3/4"],["1"],["9/8"],["3/4",null]])
for(const order of [[deliverFirst],[expireFirst],[expireFirst,deliverFirst]])
for(const clock of ["exact","none","1/2"]) {
  const j=sourceFamily({warning,order,clock});
  const check=compileHybrid(j);
  assert(["compiled","no-policy-in-exact-profile"].includes(check.status),JSON.stringify(check));
  assert.equal(check.status==="compiled",nativeOracle(j));
  comparisons++;
}


// Same truthful payload, different real delivery times. Coarsening both
// timestamps into one bucket forces an illegal common second decision.
// A first-hit in the other starting mode changes physical state but leaves
// a legal actuator commitment. No hidden scheduler index is supplied.
function stampFamily(clock) {
  const j=sourceFamily({clock});
  j.plant.initial[1]={mode:"S",x:["0","0"]};
  j.plant.modes.S=mode(["1","0"],3,[hit("9/8","V","warning")]);
  j.plant.modes.V=mode(["0","0"],0);
  j.plant.operations.a.from.push("V");
  return j;
}
const exactStamp=stampFamily("exact");
const exactControl=compileHybrid(exactStamp);
requireStatus(exactControl,"compiled");
assert(runHybrid(exactStamp,exactControl.image,{schedule:[0]}).trace.some(e=>e.kind==="cancel"));
assert(!runHybrid(exactStamp,exactControl.image,{schedule:[1]}).trace.some(e=>e.kind==="cancel"));
for(const clock of ["none","1/2"]){
  const j=stampFamily(clock);
  requireStatus(compileHybrid(j),"no-policy-in-exact-profile");
  assert.equal(nativeOracle(j),false);
}

{
  const j=source(priorityBad);
  let f=issueNative(j,nativeInitial(j)[0],["arm","a","2"])[0].frame;
  let event;
  do {event=stepNative(j,f)[0];f=event.frame;} while(event.tag!=="fire");
  assert.equal(event.op,"a");
  event=stepNative(j,f).find(e=>e.label==="warning");
  const cancel=issueNative(j,event.frame,["cancel"])[0];
  assert.equal(cancel.effect,"no-live-timer");
  assert.equal(cancel.frame.pending[0],"a"); // already irrevocable, even before commit
}



{
  // Execute the exported bytes in separate CLI processes rather than calling
  // the in-memory checker with a candidate it just produced.
  const dir=mkdtempSync(join(tmpdir(),"ss-race-cli-"));
  try {
    const authored=join(dir,"job.json"), image=join(dir,"image.json");
    const cmd=(...args)=>spawnSync(process.execPath,
      [fileURLToPath(new URL("./cli.mjs",import.meta.url)),...args],{encoding:"utf8"});
    writeFileSync(authored,JSON.stringify(job));
    const built=cmd("compile",authored);
    assert.equal(built.status,0,built.stderr);
    writeFileSync(image,built.stdout);
    const checked=cmd("check",authored,image);
    assert.equal(checked.status,0,checked.stdout);
    requireStatus(JSON.parse(checked.stdout),"verified");
    for(const schedule of ["[0]","[1,1]"]){
      const executed=cmd("run",authored,image,schedule);
      assert.equal(executed.status,0,executed.stdout);
      requireStatus(JSON.parse(executed.stdout),"completed");
    }
    writeFileSync(authored,JSON.stringify(lateTruth));
    const refused=cmd("run",authored,image,"[0]");
    assert.equal(refused.status,1,refused.stdout);
    requireStatus(JSON.parse(refused.stdout),"refused-before-dispatch");
  } finally {rmSync(dir,{recursive:true,force:true});}
}

console.log(JSON.stringify({structuralRaceComparisons:comparisons,portable:true,controllerRows:result.image.rows.length,
  nativePrefixes:result.verifiedExecutions,early:early.trace.map(e=>e.kind+"@"+e.time),
  late:late.trace.map(e=>e.kind+"@"+e.time),
  tested:"original-law replay, silent guard, cancel-before-fire, equal-time races, real deadlines, inter-cut safety, dwell, causal timestamp coarsening, report-loss, forged branches and portable bytes"}));
