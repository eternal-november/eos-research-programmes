import assert from "node:assert/strict";
import {act,sq} from "./core.mjs";
import {codes,request,enumerate} from "./buridan.mjs";
import {buildChecked,checkInstalled,buildContinuation,checkContinuation} from "./verify-installed.mjs";
import {validateEmitted} from "./validated-build.mjs";

const world=request("inspect","paint",1601n);
const named=Object.keys(codes);
const input={...world,target:{...world.target,delivered:Object.fromEntries(named.map(op=>[op,
 op==="inspect"?["bad","ok"].map(report=>({raw:report,report,delay:0})):[{raw:"ack",report:null,delay:0}]]))},
 premises:Object.fromEntries(["initial","mission",...named.flatMap(op=>["world:"+op,"target:"+op])].map(x=>[x,"conditional-manufacturing/"+x]))};
const old=buildChecked(input);
assert.equal(old.status,"emitted");
assert.equal(checkInstalled(input,old).status,"verified-relative-to-premises");
assert.equal(old.image.rows[old.image.start].port,"i");

const revision="inspection-conditional-quality";
const suffix=(numerator,denominator)=>({
 procedure:sq(act("paint"),{op:"choose",names:["ship","reject"]},act("notify")),
 accept:true,score:["indicator",["and",["field","painted","bool"],["field","processed","bool"],["field","notified","bool"]]],
 conditionalFloors:[{numerator,denominator}]
});
const log=label=>[{port:"i",report:JSON.stringify([label])}];
const separate=(label,spec)=>buildContinuation(input,old,log(label),spec,revision);
const h=suffix("19","20"), l=suffix("9","10");
const highBad=separate("bad",h);
assert.equal(highBad.status,"emitted");
assert.equal(highBad.claimed[0],"513");
assert.equal(checkContinuation(input,old,log("bad"),h,revision,highBad).status,"verified-relative-to-premises");
assert.equal(separate("ok",h).status,"unrealizable-within-source");
assert.equal(separate("ok",suffix("1330","1459")).status,"unrealizable-within-source");
const candidates=["bad","ok"].map((label,i)=>{
 const candidate=separate(label,l);
 assert.equal(candidate.status,"emitted");
 assert.equal(checkContinuation(input,old,log(label),l,revision,candidate).status,"verified-relative-to-premises");
 assert.deepEqual(candidate.receipt.continuation.conditionalScore,[{scenario:0,numerator:"9",denominator:"10",
   mass:i===0?"540":"1460",minimumRawScore:i===0?"486":"1314"}]);
 return candidate;
});
assert.equal(checkContinuation(input,old,log("ok"),l,revision,candidates[0]).status,"stale-premises");
const forged=structuredClone(candidates[1]);forged.receipt.continuation.conditionalScore[0].mass="2000";
assert.equal(checkContinuation(input,old,log("ok"),l,revision,forged).status,"stale-premises");
assert.equal(checkContinuation(input,old,log("ok"),l,revision,{...candidates[0],receipt:candidates[1].receipt}).status,"threshold-failed");
assert.equal(separate("bad",{...h,floors:["0"]}).status,"invalid-specification");
assert.equal(separate("bad",suffix("1","0")).status,"invalid-specification");
const {source,doctrine,...shared}=input;
assert.equal(buildChecked({...shared,specification:l}).status,"unresolved");
assert.match(validateEmitted({...shared,specification:l},candidates[1].image).reason,/unconditioned population/);

const second={...input,initial:[...input.initial,{...input.initial[1],g:1}],
 doctrine:{...input.doctrine,floors:[1601n,1300n]}};
const two=buildChecked(second);
assert.equal(two.status,"emitted");
const secondSpec={...l,conditionalFloors:[...l.conditionalFloors,...l.conditionalFloors]};
const outside=buildContinuation(second,two,log("bad"),secondSpec,revision);
assert.equal(outside.status,"unresolved");
assert.deepEqual(outside.holes,[{requires:{sort:"positive conditional mass",scenario:1}}]);

// Replay the original plant, not the lowered rows: install the checked
// suffix after its triggering report, with the prior inspection command.
const rows=[{port:old.image.rows[old.image.start].port,exits:{}}];
for(const [i,label] of ["bad","ok"].entries()){
 const image=candidates[i].image, offset=rows.length;
 rows[0].exits[log(label)[0].report]=image.start+offset;
 for(const row of image.rows)rows.push(row.done?{done:true}:{port:row.port,
   exits:Object.fromEntries(Object.entries(row.exits).map(([report,to])=>[report,to+offset]))});
}
const replay=enumerate({start:0,rows},null,(step,x)=>step===0?JSON.stringify([x]):"[]");
function qualityByReport(result,expected){
 const group=Object.fromEntries(["bad","ok"].map(label=>[label,{mass:0,score:0}]));
 for(const [key,n] of Object.entries(result.traces)){
   const [actions,reports,passed]=key.split(":"), label=reports.split(",")[0];
   assert.equal(actions,"ip"+expected[label]+"n");
   group[label].mass+=n;
   if(passed==="true")group[label].score+=n;
 }
 return group;
}
const actual=qualityByReport(replay,{bad:"r",ok:"s"});
// Paint has no usable delivered observation, so the only alternative
// at each prefix is the other disposition.
const alternate=qualityByReport(enumerate(null,{order:["i","p"],rule:{bad:"s",ok:"r"}}),{bad:"s",ok:"r"});
assert.deepEqual(alternate,{bad:{mass:540,score:0},ok:{mass:1460,score:57}});
assert.equal(replay.successes,1843);
assert.deepEqual(actual,{bad:{mass:540,score:513},ok:{mass:1460,score:1330}});
assert.deepEqual(candidates.map(c=>Number(c.claimed[0])),[actual.bad.score,actual.ok.score]);
console.log(JSON.stringify({conditional:actual,passedAt19Over20:"bad",separateThreshold:true,
  combined:replay.successes,absentScenario:outside.holes[0].requires.scenario}));
