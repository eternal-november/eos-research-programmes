import {decodeRunner,attachRunnerLaw} from "./sealed-runner.mjs";
import {lowerAtRunnerReturn,checkRunnerLower} from "./runner-cut.mjs";
import {elaborateWorldTables} from "./world-tables.mjs";
import {elaborateSpecification,MissingStateValue} from "./specification.mjs";
import {deliverOutcome} from "./target.mjs";
import {prepareTarget} from "./core.mjs";
import {add,mul,cmp,one,zero,rational,show} from "./rational.mjs";

const record=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
const exact=(x,keys)=>record(x)&&Object.keys(x).length===keys.length&&keys.every(k=>Object.hasOwn(x,k));
const invalid=(reason)=>({status:"invalid-stochastic-authority",reason});
const residual=(sort)=>({status:"unresolved",holes:[{requires:{sort}}]});

function isStochasticAuthority(input){
 return input?.worldDescription?.kind==="stochastic-authority";
}

// Full-information nature chooses the lottery after a command and before
// this draw. It may choose again next turn. Alternative primitive names
// are interpretation data, not new command ports or delivered reports.
function elaborateStochasticAuthority(raw){
 let decl;
 try{decl=structuredClone(raw.worldDescription);}catch{return invalid("expected closed authored world");}
 const withRunner=record(decl)&&Object.hasOwn(decl,"runner");
 if(!exact(decl,["kind","authority","plant","menus",...(withRunner?["runner"]:[])])||
    decl.authority!=="full-state-after-command"||raw.semantics!=="weighted"||raw.interpretation!=="exact"||
    Object.hasOwn(raw,"world")||!record(decl.plant)||decl.plant.semantics!=="weighted"||
    Object.hasOwn(decl.plant,"parameterContext")||!record(decl.plant.cells)||!record(decl.plant.sorts)||
    Object.values(decl.plant.cells).some(t=>!Array.isArray(decl.plant.sorts[t]))||!record(decl.plant.modules)||
    !Object.values(decl.plant.modules).every(m=>record(m)&&Object.values(m).every(op=>
     record(op)&&!Object.hasOwn(op,"provider")&&!Object.hasOwn(op,"openCases"))))
   return invalid("expected exact finite stochastic plant and explicit fresh full-state authority");
 if(!record(raw.specification)||["during","conditionalFloors","flowSafety","flowGoal"].some(k=>Object.hasOwn(raw.specification,k))||
    !record(raw.target)||["eventProtocol","flowInterface","rowSemantics","maxRows"].some(k=>Object.hasOwn(raw.target,k)))
   return residual("finite target with one command and deterministic report delivery per step");
 const native=elaborateWorldTables(decl.plant);
 if(native.status!=="checked")return native;
 const primitives=record(decl.menus)?Object.keys(decl.menus):[];
 if(!primitives.length||primitives.length>32||primitives.some(name=>{
   const menu=decl.menus[name];
   return !name||name==="__proto__"||!Array.isArray(menu)||!menu.length||menu.length>32||
      new Set(menu).size!==menu.length||!Array.from(menu).every(x=>typeof x==="string"&&Object.hasOwn(native.world.kernels,x));
 }))return invalid("expected nonempty qualified lottery menus");
 const runner=withRunner?decodeRunner(decl.runner,primitives):null;
 if(runner&&runner.status!=="checked-runner")return runner;
 const commands=runner?[...runner.calls.keys()]:primitives;
 if(commands.length>32)return invalid("too many runner calls");
 const target=structuredClone(raw.target),byReport=new Map();
 if(!record(target.delivered)||!Array.isArray(target.ports)||
    target.ports.some(p=>!record(p)||p.kind!=="command"||!commands.includes(p.op)))
   return invalid("only menu commands may bind target ports");
 for(const op of commands){
   const input=target.delivered[op],reports=new Map();
   if(!Array.isArray(input)||!input.length)return residual("deterministic delivery of stochastic authority reports");
   for(const d of input){
     if(!record(d)||typeof d.raw!=="string"||!(d.report===null||typeof d.report==="string")||
        !Number.isSafeInteger(d.delay)||d.delay<0||reports.has(d.raw))
       return residual("deterministic delivery of stochastic authority reports");
     reports.set(d.raw,{report:d.report,delays:[d.delay]});
   }
   byReport.set(op,reports);
 }
 const specification=structuredClone(raw.specification);
 const typed=elaborateSpecification({...raw,world:native.world,specification},{runner:!!runner});
 if(typed.status!=="checked")return typed;
 const {doctrine}=typed.input;
 function lotteries(op,x){
   return decl.menus[op].flatMap(name=>{
     const k=native.world.kernels[name](x);
     if(k===null)return [];
     const rows=k.filter(y=>y.n>0n).map(y=>({label:y.label,x:y.x,p:rational(y.n,y.d)}));
     const total=rows.reduce((r,{p})=>add(r,p),zero);
     if(!rows.length||cmp(total,one)!==0n)throw Error("lottery must have total probability one");
     return [{name,rows}];
   });
 }
 const runnerLaw=runner?attachRunnerLaw(runner,lotteries,typed.input.runnerGuard?.holds):null;
 const ops=Object.fromEntries(commands.map(op=>[op,z=>{
   if(runnerLaw)return [...runnerLaw(op,z.x).outcomes.values()].map(({label,x})=>[label,{...z,x}]);
   const lawful=lotteries(op,z.x);
   return lawful.length?lawful.flatMap(({rows})=>rows.map(({label,x})=>[label,{...z,x}])):null;
 }]));
 const {worldDescription:_d,...remaining}=raw;
 const {duringRunner:_g,...outer}=specification;
 const lower={...remaining,target,world:{ops,stateFields:native.world.stateFields},semantics:"support",
   specification:{...outer,score:0,floors:doctrine.floors.map(()=>"0")}};
 return {status:"checked",scope:{world:decl,score:typed.assertion.score,floors:doctrine.floors.map(String)},
    lower,doctrine,lotteries,byReport,runner,runnerLaw};
}

// A proof tree from the independent sure-support checker is required.
// The controller is already fixed. At each hidden state nature minimizes
// across the authored whole lotteries, not their individual successors.
function evaluateStochasticAuthority(meta,artifact,proof,commands){
 const ports=prepareTarget(meta.lower.target,commands);
 if(ports.status!=="checked")return ports;
 const actions=new Map(Object.entries(ports.resolved).map(([a,p])=>[p,a]));
 const memo=new WeakMap();let work=0;
 function visit(cut,state){
   if(cut.done)return rational(meta.doctrine.score(state.x),1n);
   const key=JSON.stringify([state.x,state.pending]);
   let m=memo.get(cut);if(!m){m=new Map();memo.set(cut,m);}
   if(m.has(key))return m.get(key);
   if(++work>100000)throw Error("checked evaluation budget");
   const row=artifact.image.rows[cut.pc],action=actions.get(row.port);
   function continuation(label,x){
     const rule=meta.byReport.get(action).get(label);
     if(!rule)throw Error("missing qualified delivery");
     const [[observation,y]]=deliverOutcome(rule,state,{x});
     const next=Object.hasOwn(cut.next,observation)&&cut.next[observation];
     if(!next||row.exits[observation]!==next.pc)throw Error("positive-mass branch absent from installed controller");
     return visit(next,y);
   }
   if(meta.runnerLaw){
     const {rows,entry,outcomes}=meta.runnerLaw(action,state.x);
     const values=new Map([...outcomes].map(([k,{label,x}])=>[k,continuation(label,x)]));
     const payoff=k=>values.get(k), result=lowerAtRunnerReturn(rows,entry,payoff);
     if(result.status!=="exact-lower-at-return")throw Error("runner value is unresolved");
     const checked=checkRunnerLower(rows,entry,payoff,result.certificate);
     if(!checked||cmp(checked,result.value)!==0n)throw Error("runner certificate rejected");
     m.set(key,checked);return checked;
   }
   const lawful=meta.lotteries(action,state.x);
   if(!lawful.length)throw Error("empty environment menu on an admitted history");
   let best=null;
   for(const {rows} of lawful){
     let v=zero;
     for(const {label,x,p} of rows)
       v=add(v,mul(p,continuation(label,x)));
     best=best===null||cmp(v,best)<0n?v:best;
   }
   m.set(key,best);
   return best;
 }
 try{
   const value=meta.doctrine.floors.map(()=>zero);
   for(const {x,g,w} of meta.lower.initial)
     value[g]=add(value[g],mul(rational(w,1n),visit(proof.delivery,{x,pending:[]})));
   const unmet=value.flatMap((v,i)=>cmp(v,rational(meta.doctrine.floors[i],1n))<0n?[i]:[]);
   return {status:unmet.length?"stochastic-authority-threshold-failed":"evaluated",value:value.map(show),
      ...(unmet.length?{scenarios:unmet}:{})};
 }catch(e){return e instanceof MissingStateValue?e.result():{status:"uncertified-stochastic-authority",reason:e.message};}
}
export {isStochasticAuthority,elaborateStochasticAuthority,evaluateStochasticAuthority};
