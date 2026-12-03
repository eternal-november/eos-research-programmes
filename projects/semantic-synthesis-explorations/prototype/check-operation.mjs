
import {mkdtempSync,writeFileSync,readFileSync,readdirSync,rmSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {openSQLite} from "./sqlite-driver.mjs";
import {advance} from "./core.mjs";
import {buildChecked,checkInstalled} from "./verify-installed.mjs";
import {reservationWorld} from "./reservation-world.mjs";
import {exportInvocation,exportInvocationComponent} from "./operation.mjs";
const original=reservationWorld(), built=buildChecked(original), expansion=exportInvocation(original,built);
if(expansion.status!=="exported")throw Error("could not export");
const choices=["send","priority"];
const specification=JSON.parse(readFileSync(new URL("./dispatch-specification.json",import.meta.url),"utf8"));
const measureCost="modeled-command-cost",pricing="reservation-dispatch-contract/v1",measureLaw="logical-command-cost/v1";
const price=(operation,n,at)=>({[measureCost]:{operation,measure:measureCost,contract:measureLaw,revision:pricing,at,lo:n,hi:n}});
const costScope=keys=>({[measureCost]:{contract:measureLaw,revision:pricing,before:[],after:keys}});
const stateFields={used:"int",mark:"int",open:"bool",bad:"bool",completed:"bool",mode:"text",ordinaryDone:"int"};
const usable=x=>x.used===1&&x.mark===1&&!x.open&&!x.bad;
const dispatchPatch=(name,x,elapsed)=>usable(x)?{completed:true,mode:name,ordinaryDone:elapsed+3}:null;
const dispatchCost=name=>name==="send"?3:1;
const finish=(name,z)=>{
 const patch=dispatchPatch(name,z.x,z.elapsed);
 return patch?[["ok",{...z,edgeEvidence:price(name,dispatchCost(name),[name]),x:{...z.x,...patch}}]]:null;
};
function requestClient(collapse,spec=specification,fields=stateFields){
 const commands=["fulfil",...choices], events=collapse?["done"]:["done:4","done:5","done:9"];
 const delivered=(names)=>names.map(raw=>({raw,report:raw,delay:0}));
 const deps=["initial","mission",...commands.flatMap(op=>["world:"+op,"target:"+op])];
 return {world:{stateFields:fields,effectEvidence:{fulfil:costScope([["elapsed"]]),send:costScope([["x","mode"]]),priority:costScope([["x","mode"]])},ops:{fulfil:z=>{
  const rows=expansion.invoke(z);return rows?.map(([report,state])=>[collapse?"done":report,
   {...state,edgeEvidence:price("fulfil",state.elapsed,[state.elapsed])}])??null;
 },send:z=>finish("send",z),priority:z=>finish("priority",z)}},
 specification:spec,initial:original.initial,semantics:"support",interpretation:"exact",
 target:{ports:commands.map(op=>({op,kind:"command",address:op})),delivered:{fulfil:delivered(events),send:delivered(["ok"]),priority:delivered(["ok"])}},
 premises:Object.fromEntries(deps.map(k=>[k,"dispatch-v1:"+k]))};
}
const input=requestClient(false), good=buildChecked(input), bad=buildChecked(requestClient(true));
if(checkInstalled(input,good).status!=="verified-relative-to-premises")throw Error("installed caller was not verified");
const wider=structuredClone(specification);
wider.during[0].limit=12;
wider.accept[6][2][1][2]=12;
const changed=requestClient(false,wider), widened=buildChecked(changed);
if(widened.status!=="emitted"||checkInstalled(changed,widened).status!=="verified-relative-to-premises")throw Error("changed source not installed");
if(checkInstalled(changed,good).status!=="stale-premises")throw Error("changed assertion reused old receipt");
if(checkInstalled(changed,{...good,receipt:widened.receipt}).status!=="invalid-image")throw Error("verifier accepted the old policy under the new assertion");
const unbound={...stateFields};delete unbound.ordinaryDone;
const hole=buildChecked(requestClient(false,specification,unbound));
if(hole.status!=="unresolved"||hole.holes[0]?.requires?.stateField!=="ordinaryDone")throw Error("missing field was not left open");
if(buildChecked(requestClient(false,specification,{...stateFields,ordinaryDone:"text"})).status!=="invalid-specification")throw Error("contradictory field sort was accepted");
const missingValue=requestClient(false);
const oldSend=missingValue.world.ops.send;
missingValue.world.ops.send=z=>oldSend(z)?.map(([o,q])=>{const {ordinaryDone,...x}=q.x;return [o,{...q,x}];})??null;
const absent=buildChecked(missingValue);
if(absent.status!=="unresolved"||absent.holes[0]?.requires?.at!=="terminal state")throw Error("missing terminal value was treated as a failed assertion");
if(good.status!=="emitted"||bad.status!=="uncertified")throw Error("wrong consumer exposure");
const actions=Object.fromEntries(Object.entries(good.image.rows[good.image.start].exits).map(([k,v])=>[JSON.parse(k)[0],good.image.rows[v].port]));
if(actions["done:4"]!=="send"||actions["done:5"]!=="send"||actions["done:9"]!=="priority")throw Error("lost caller obligation");
const initial=original.initial[0];
if(expansion.invoke({...initial,x:{...initial.x,used:1}})!==null)throw Error("outside qualified initial state");
if(expansion.invoke({...initial,w:2n})!==null||
   expansion.invoke({...initial,g:1})!==null||
   expansion.invoke({...initial,elapsed:3})!==null||
   expansion.invoke({...initial,pending:[{report:"queued",delay:1}]})!==null)throw Error("outside qualified call witness");
const seen=expansion.invoke(initial);
seen[0][1].x.bad=true;

// Present the caller using the same registered local-world interface as the
// battery path. Only the settled projection and checked command count cross
// the call boundary; the source never receives the reservation's internals.
const entryPorts={used:"int",mark:"int",bad:"bool",open:"bool",fault:"bool"};
const returned={used:"int",mark:"int",bad:"bool",open:"bool",fault:"bool"};
const callRevision="sqlite-reservation-call/v1";
const callProvider=exportInvocationComponent(original,built,{revision:callRevision,
 entrySorts:entryPorts,returnSorts:returned,countSlot:"callSteps"});
if(callProvider.status!=="exported")throw Error("verified reservation did not elaborate as a component");
const portsTo=(sorts,mapping)=>Object.fromEntries(Object.entries(sorts).map(([k,v])=>[k,mapping[v]??v]));
const sorts={flag:[false,true],num:Array.from({length:13},(_,i)=>i),mode:["send","priority"]};
const mapping={bool:"flag",int:"num",text:"mode"};
const dispatchReads={used:"int",mark:"int",bad:"bool",open:"bool",callSteps:"int"};
const dispatchWrites={completed:"bool",mode:"text",ordinaryDone:"int"};
let callQueries=0;
const rawDispatch={},registry=new Map([["reservation",{...callProvider.provider,analyze(q){
 callQueries++;return callProvider.provider.analyze(q);
}}]]);
for(const name of choices){
 const id="dispatch:"+name;
 rawDispatch[name]={read:portsTo(dispatchReads,mapping),write:portsTo(dispatchWrites,mapping),
  provider:{id,revision:pricing}};
 registry.set(id,{read:dispatchReads,write:dispatchWrites,revision:pricing,semantics:"support",
  effects:{[measureCost]:{contract:measureLaw,revision:pricing,before:[],after:[["mode"]]}},
  run(data){
   const patch=dispatchPatch(name,data,data.callSteps);
   return patch?[{label:"ok",patch,edgeEvidence:price(name,dispatchCost(name),[name])}]:null;
  }});
}
const {world:_unused,...outer}=input;
const encoded={...outer,worldProviders:registry,worldDescription:{semantics:"support",sorts,
 cells:portsTo({...entryPorts,callSteps:"int",...dispatchWrites},mapping),
 modules:{reservation:{invoke:{
  read:portsTo(entryPorts,mapping),write:portsTo({...returned,callSteps:"int"},mapping),
  provider:{id:"reservation",revision:callRevision}
 }},dispatch:rawDispatch},
 bind:{reservation:Object.fromEntries(Object.keys({...entryPorts,callSteps:"int"}).map(k=>[k,k])),
  dispatch:Object.fromEntries(Object.keys({...dispatchReads,...dispatchWrites}).map(k=>[k,k]))},
 sync:{fulfil:{with:[["reservation",callProvider.operation]],report:"reservation"},
  ...Object.fromEntries(choices.map(name=>[name,{with:[["dispatch",name]],report:"dispatch"}]))}
}};
const solver=process.argv.includes("--bounded-table")?(await import("./solve-smt2.mjs")).solveSMTTable:null;
const bounded=input=>({...input,target:{...input.target,rowSemantics:"admitted-delivery",maxRows:4}});
const boundedCandidates=[];
for(const [problem,expected] of [[encoded,good],[{...encoded,specification:wider},widened]]){
 const candidate=buildChecked(problem);
 if(candidate.status!=="emitted"||checkInstalled(problem,candidate).status!=="verified-relative-to-premises"||
    JSON.stringify(candidate.image)!==JSON.stringify(expected.image))
  throw Error("composed checked call changed the independently replayed outer controller");
 if(solver){
   const input=bounded(problem), compact=buildChecked(input,{solveTable:solver});
   if(compact.status!=="emitted"||compact.interpretation!=="exact"||
      checkInstalled(input,compact).status!=="verified-relative-to-premises")
     throw Error("bounded target lost the verified command count from its closed component call");
   boundedCandidates.push(compact);
 }
}
const noCallProofs=new Map(registry);
noCallProofs.set("reservation",{...registry.get("reservation"),analyze:()=>null});
const blockedCall=buildChecked({...encoded,worldProviders:noCallProofs});
if(callQueries===0||blockedCall.status!=="uncertified"||
   !blockedCall.blocked.some(x=>x.status==="missing-evidence"&&x.obligation.operation==="fulfil"))
 throw Error("the caller did not depend on checked evidence from the sealed call");
if(solver){
 const input=bounded({...encoded,worldProviders:noCallProofs});
 const result=buildChecked(input,{solveTable:solver});
 if(result.status!=="uncertified"||!result.blocked.some(x=>x.status==="missing-evidence"&&x.obligation.operation==="fulfil")||
    checkInstalled(input,boundedCandidates[0]).status!=="uncertified")
   throw Error("bounded target accepted a withdrawn sealed call analysis");
}
const outOfScope={...encoded,initial:[{...initial,x:{...initial.x,used:1}}]};
const wrongRevision=structuredClone(encoded.worldDescription);
wrongRevision.modules.reservation.invoke.provider.revision+=":different";
if(buildChecked(outOfScope).status==="emitted"||
   buildChecked({...encoded,worldDescription:wrongRevision}).status!=="unresolved")
 throw Error("the declared call expanded beyond its checked entry or provider revision");

const disturbed=reservationWorld({transactional:false});
for(const op of ["reserve","record"])original.world.ops[op]=disturbed.world.ops[op];
const retained=expansion.invoke(initial);
if(retained.some(([,s])=>s.x.bad)||retained.map(([o])=>o).sort().join(":")!=="done:4:done:5:done:9")throw Error("checked result drifted");
if(checkInstalled(original,built).status!=="invalid-image"||
   exportInvocation(original,built).verification!=="invalid-image")throw Error("re-export accepted changed world laws");
const nested=exportInvocation(input,good);
if(nested.status!=="exported"||nested.invoke(initial)?.length!==3)throw Error("checked portable caller could not be used as an operation");
const summary={actions,withoutReturnEvidence:bad.status};
built.image.rows[built.image.start].done=true;
if(expansion.program().rows[expansion.program().start].done)throw Error("unsealed caller-owned image");
function play(image,perform){
 let pc=image.start, count=0;
 while(!image.rows[pc]?.done){
  const row=image.rows[pc];
  if(!row||count>=image.rows.length)throw Error("malformed installed program");
  const v=advance(image,pc,perform(row.port));count++;
  if(v.status!=="running")throw Error("unexpected installed event");
  pc=v.pc;
 }
 return count;
}
const runDirectory=mkdtempSync(join(tmpdir(),"semantic-operation-"));
try{
 const cases=[];
 const testedImages=solver?boundedCandidates.map(x=>x.image):[good.image,widened.image];
 for(const [image,deadline] of [[testedImages[0],10],[testedImages[1],12]])for(const fault of ["none","before","after"]){
  const device=openSQLite(join(runDirectory,deadline+"-"+fault+".db"),{disconnect:fault});
  let count=0,mode=null;
  let outward=0;
  try{
   outward=play(image,port=>{
    if(port==="fulfil"){
      if(count!==0)throw Error("inner call repeated");
      count=play(expansion.program(),inner=>{
       const report=device.perform(inner);
       const watch=device.durable();if(watch.used!==watch.mark||watch.used>1)throw Error("non-atomic intermediate effect");
       return JSON.stringify([report]);
      });
      return JSON.stringify(["done:"+count]);
    }
    if(port!=="priority"&&port!=="send"||mode!==null)throw Error("invalid dispatch");
    const durable=device.durable();
    if(durable.used!==1||durable.mark!==1||device.open())throw Error("caller dispatched an uncommitted order");
    mode=port;
    writeFileSync(join(runDirectory,deadline+"-"+fault+"."+mode+".queue"),JSON.stringify({order:"R",quantity:durable.used}),{flag:"wx"});
    return JSON.stringify(["ok"]);
   });
   const path=join(runDirectory,deadline+"-"+fault+"."+mode+".queue");
   const found=JSON.parse(readFileSync(path,"utf8"));
   const elapsed=count+(mode==="send"?3:1), matching=readdirSync(runDirectory).filter(n=>n.startsWith(deadline+"-"+fault+".")&&n.endsWith(".queue"));
   if(outward!==2||matching.length!==1||found.order!=="R"||found.quantity!==1||
      elapsed>deadline||(mode==="priority"&&count+3<=deadline))throw Error("native caller violated source");
   cases.push({deadline,fault,count,mode,elapsed});
  }finally{device.close();}
 }
 if(cases.map(c=>[c.count,c.mode,c.elapsed].join("/")).join()!=="4/send/7,9/priority/10,5/send/8,4/send/7,9/send/12,5/send/8")throw Error("native route mismatch");
 console.log(JSON.stringify({...summary,native:cases,...(solver?{boundedTableRows:boundedCandidates.map(x=>x.image.rows.length)}:{})}));
}finally{rmSync(runDirectory,{recursive:true,force:true});}

const qualifiedCall=requestClient(false), measure="call-command-count", contract="verified-call-steps/v1", revision="reservation-operation/v1";
const call=qualifiedCall.world.ops.fulfil;
qualifiedCall.world.effectEvidence.fulfil[measure]={contract,revision,before:[["x","fault"]],after:[["elapsed"]]};
qualifiedCall.world.ops.fulfil=z=>call(z)?.map(([label,state])=>{
 const n=state.elapsed;
 return [label,{...state,edgeEvidence:{...state.edgeEvidence,[measure]:{contract,revision,measure,operation:"fulfil",at:[z.x.fault,n],lo:n,hi:n}}}];
})??null;
const withLimit=limit=>({...qualifiedCall,specification:{...specification,
 during:[...specification.during,{commands:["fulfil"],measure,relation:"at-most",limit}]}});
const allowed=buildChecked(withLimit(9)), tooWeak=buildChecked(withLimit(8));
if(allowed.status!=="emitted"||!allowed.reasoning.effects.some(e=>e.obligations?.[0]?.endpoint==="hi")||
  checkInstalled(withLimit(9),allowed).status!=="verified-relative-to-premises"||tooWeak.status!=="uncertified"||
  !tooWeak.blocked.some(b=>b.obligation.measure===measure&&b.endpoint===9))
 throw Error("serial call evidence was not consumed by the generated upper-bound implication");

const asLocal=structuredClone(specification);
asLocal.during[0].relation="at-most";
const weakInput=requestClient(false,asLocal), weak=buildChecked(weakInput);
if(weak.status!=="emitted"||checkInstalled(weakInput,{...widened,receipt:weak.receipt}).status!=="verified-relative-to-premises")
 throw Error("expected per-command bounds alone to admit the over-budget execution");
const forced=checkInstalled(input,{...widened,receipt:good.receipt});
if(forced.status!=="uncertified"||!forced.blocked.some(b=>b.obligation.operation==="send"&&b.remaining===1&&b.endpoint===3))
 throw Error("the generated residual did not account for the earlier call");
