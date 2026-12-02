import {compileController} from "./core.mjs";
import {request,enumerate,manufactureBindings,manufactureWorld} from "./buridan.mjs";
const ip=request("inspect","paint",1601n),pi=request("paint","inspect",1601n);
const x=compileController(ip), y=compileController(pi),bestSwapped=compileController({...pi,doctrine:{...pi.doctrine,floors:[0n]}});
if(x.status!=="emitted"||y.status!=="unrealizable-within-source"||bestSwapped.status!=="emitted")throw Error("wrong source assessment");
const first=enumerate(x.program),second=enumerate(bestSwapped.program);
const strategies=order=>Object.fromEntries(["s","r"].flatMap(bad=>["s","r"].map(ok=>[bad+ok,enumerate(null,{order,rule:{bad,ok}}).successes])));
const direct={inspectFirst:strategies(["i","p"]),paintFirst:strategies(["p","i"])};
if(x.plan.value[0]!==BigInt(first.successes)||Math.max(...Object.values(direct.inspectFirst))!==first.successes||first.successes!==1843)throw Error("published repro");
if(bestSwapped.plan.value[0]!==BigInt(second.successes)||Math.max(...Object.values(direct.paintFirst))!==second.successes||second.successes!==1330)throw Error("swapped repro");
const badRow=x.program.rows.slice(), original=badRow[x.program.start];
const exits={...original.exits}; delete exits.bad;
badRow[x.program.start]={...original,exits};
if(enumerate({...x.program,rows:badRow}).status!=="outside-contract")throw Error("generated branch bypassed");
const simple=direct.inspectFirst.ss;
if(simple>=1601||first.successes<=simple)throw Error("trivial baseline");
console.log(JSON.stringify({publishedAuthoredOrder:first,matchedPaintFirst:second,publishedThresholdReordered:y.status,matchedEnumeration:direct,removedBranch:"rejected"}));

const openWiring=request("inspect","paint",1601n,{...manufactureBindings,inspection:{}});
const miswired=compileController(request("paint","inspect",1601n,{...manufactureBindings,inspection:{indexed:"flaw"}}));
if(openWiring.status!=="unresolved"||openWiring.holes[0].slot!=="indexed"||miswired.status!=="emitted"||
   miswired.plan.value[0]!==1843n||enumerate(miswired.program).successes!==1330)
 throw Error("wrong sensor wiring not distinguished from physical execution");

const revise=()=>structuredClone(manufactureWorld);
const incomplete=revise();
incomplete.modules.inspection.read.cases.pop();
const missing=request("inspect","paint",1601n,manufactureBindings,incomplete);
if(missing.status!=="unresolved"||!missing.holes.some(h=>h.sort==="world-kernel-cases"&&h.op==="read"))
 throw Error("unmodeled outcome was mistaken for a disabled action");
const inconsistent=revise();
inconsistent.modules.inspection.read.cases[1].outcomes[0].mass="8";
if(request("inspect","paint",1601n,manufactureBindings,inconsistent).status!=="invalid-world")
 throw Error("nonconserving supplied world was admitted");
const blind=revise();
blind.modules.inspection.read.cases[1].outcomes=[{mass:"10",label:"ok",patch:{}}];
if(compileController(request("inspect","paint",1601n,manufactureBindings,blind)).status!=="unrealizable-within-source")
 throw Error("changed kernel did not change what the specification can achieve");
