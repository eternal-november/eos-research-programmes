import {runnerCut} from "./runner-cut.mjs";
import {deliverOutcome} from "./target.mjs";
import {OpenKernelCase} from "./world.mjs";

const record=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
const exact=(x,keys)=>record(x)&&Object.keys(x).length===keys.length&&keys.every(k=>Object.hasOwn(x,k));
const name=x=>typeof x==="string"&&x.length>0;
const rejected=(reason)=>({status:"invalid-runner",reason});
function decodeRunner(data,primitiveNames){
 if(!exact(data,["return","ports","calls"])||!["sure","almost-sure"].includes(data.return)||
    !record(data.ports)||!record(data.calls))
   return rejected("expected a sealed runner, return requirement and named calls");
 const ports=new Map(Object.entries(data.ports)), calls=new Map();
 if(!ports.size||ports.size!==primitiveNames.length||!primitiveNames.every(k=>ports.has(k))||
    ![...ports.values()].every(name)||new Set(ports.values()).size!==ports.size)
   return rejected("each lower command requires a distinct primitive address");
 for(const [op,call] of Object.entries(data.calls)){
   if(!name(op)||!exact(call,["entry","nodes"])||!record(call.nodes)||!name(call.entry)||
      !Object.hasOwn(call.nodes,call.entry)||Object.keys(call.nodes).length>128)
     return rejected("invalid runner call entry");
   const nodes=new Map();
   for(const [id,node] of Object.entries(call.nodes)){
     if(!name(id)||!exact(node,["primitive","on"])||!ports.has(node.primitive)||!record(node.on))
       return rejected("runner node must issue one declared lower command");
     const on=new Map();
     for(const [label,e] of Object.entries(node.on)){
       if(exact(e,["go"])&&name(e.go)&&Object.hasOwn(call.nodes,e.go))on.set(label,{go:e.go});
       else if(exact(e,["return"])&&typeof e.return==="string")on.set(label,{return:e.return});
       else return rejected("runner reply must select a node or return, not both");
     }
     nodes.set(id,{primitive:node.primitive,address:ports.get(node.primitive),on});
   }
   calls.set(op,{entry:call.entry,nodes});
 }
 if(!calls.size)return rejected("runner has no upper calls");
 return {status:"checked-runner",calls,progress:data.return};
}
const identity=x=>Object.keys(x).sort().map(k=>[k,x[k]]);
// Build the product with the original native law. The node update uses only
// the lower report; the full plant state belongs to the proof, not the code.
function attachRunnerLaw(runner,lotteries,guard){
 const perCall=new Map();
 function callLaw(op,initial){
   const call=runner.calls.get(op);
   if(!call)throw Error("undeclared runner call");
   let cache=perCall.get(op);if(!cache){cache=new Map();perCall.set(op,cache);}
   const scope=JSON.stringify(identity(initial));
   if(cache.has(scope))return cache.get(scope);
   const rows=[], entries=[], index=new Map(), outcomes=new Map();
   function hole(sort,data){
     const e=new OpenKernelCase("sealed-runner",op,data);e.requires.sort=sort;throw e;
   }
   function add(node,x){
     const key=JSON.stringify([node,identity(x)]);
     if(!index.has(key)){
       if(entries.length>=128)hole("sealed-runner-expansion-budget",{call:op});
       index.set(key,entries.length);entries.push({node,x});
     }
     return index.get(key);
   }
   add(call.entry,initial);
   for(const {node,x} of entries){
     const here=call.nodes.get(node);
     if(guard&&!guard(x))hole("sealed-runner-invariant-unproved",{node});
     const menu=lotteries(here.primitive,x);
     if(!menu.length)hole("enabled-sealed-runner-primitive",{node,primitive:here.primitive});
     rows.push(menu.map(({rows})=>rows.map(({label,x,p})=>{
       const edge=here.on.get(label);
       if(!edge)hole("sealed-runner-lower-report-handler",{node,lowerReport:label});
       if(Object.hasOwn(edge,"go"))return {next:add(edge.go,x),p};
       if(guard&&!guard(x))hole("sealed-runner-invariant-unproved",{node,lowerReport:label});
       const exit=JSON.stringify([edge.return,identity(x)]);
       if(!outcomes.has(exit))outcomes.set(exit,{label:edge.return,x});
       return {exit,p};
     })));
   }
   const cut=runnerCut(rows,0);
   if(cut.status!=="checked-cut"||!(runner.progress==="sure"?cut.sureReturn:cut.almostSureReturn))
     hole("sealed-runner-"+runner.progress+"-return",{call:op});
   const law={rows,entry:0,outcomes};
   if(cache.size>=1024)hole("sealed-runner-entry-budget",{call:op});
   cache.set(scope,law);return law;
 }
 return callLaw;
}
// Realize the same command transducer, without sampling the proof laws.
// The adapter must serialize actual lower command/report pairs. At this
// boundary, delays are in upper return cuts, not lower steps or wall time.
function runnerStream(upper,runner,target){
 const opAt=new Map(target.ports.map(p=>[p.address,p.op]));
 const rules=new Map(Object.entries(target.delivered).map(([op,entries])=>[
   op,new Map(entries.map(x=>[x.raw,{report:x.report,delays:[x.delay]}]))]));
 let state=upper.current(), op, call,node, pending=[], count=0;
 function start(){
   if(state.status!=="command")return;
   op=opAt.get(state.address);call=runner.calls.get(op);
   node=call.entry;count=0;
 }
 const current=()=>state.status==="command"?
   {status:"command",address:call.nodes.get(node).address,step:state.step,lowerStep:count}:
   {...state};
 function stop(status){state={status,step:state.step,lowerStep:count};return current();}
 function receiveLower(label){
   if(state.status!=="command")return current();
   if(typeof label!=="string")return stop("invalid-lower-report");
   const e=call.nodes.get(node).on.get(label);
   if(!e)return stop("outside-runner-contract");
   if(Object.hasOwn(e,"go")){
     if(!Number.isSafeInteger(count+1))return stop("runner-stream-counter-exhausted");
     node=e.go;count++;return current();
   }
   const rule=rules.get(op)?.get(e.return);
   if(!rule)return stop("outside-runner-contract");
   const [[reports,next]]=deliverOutcome(rule,{pending},{});
   pending=next.pending;state=upper.receive(JSON.parse(reports));start();
   return current();
 }
 start();
 return {status:"ready",current,receiveLower};
}

export {decodeRunner,attachRunnerLaw,runnerStream};
