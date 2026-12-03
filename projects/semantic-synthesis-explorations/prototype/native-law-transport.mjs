import {isDeepStrictEqual as same} from "node:util";
import {add,sub,mul,neg,zero,parseRat,cmp,show} from "./rational.mjs";
import {hullMembership} from "./rational-hull.mjs";
import {prepareAffineFlow} from "./affine-flow.mjs";
import {elaborateSampledFlow} from "./sampled-flow.mjs";
import {elaborateStochasticAuthority} from "./stochastic-authority.mjs";
import {prepareTarget} from "./core.mjs";
import {checkInstalled} from "./verify-installed.mjs";

const unresolved=(reason,context={})=>({status:"native-transport-unresolved",reason,...context});
const refused=(reason,context={})=>({status:"native-transport-refused",reason,...context});
const compactState=x=>Object.entries(x).sort(([a],[b])=>a<b?-1:a>b?1:0);
const key=(command,state)=>JSON.stringify([command,compactState(state)]);
const distinctScope=entries=>[...new Map(entries.map(e=>[key(e.command,e.state),e])).values()];
function qualifiedResult(result,reason,context){
 return result.status==="outside-hull"?refused(reason,context):unresolved(result.status,context);
}
function probabilities(menu){
 return menu.map(({name,rows})=>{
   const law=new Map();
   for(const {label,x,p} of rows){
     const atom=key(label,x);
     law.set(atom,add(law.get(atom)??zero,p));
   }
   return {name,law};
 });
}
function compareMenus(before,after,scope,budget){
 if(!same(before.target,after.target))return refused("target delivery or command authority changed");
 const a=elaborateStochasticAuthority(before),b=elaborateStochasticAuthority(after);
 if(a.status!=="checked"||b.status!=="checked")return unresolved("checked stochastic law presentation");
 const A=a.scope.world.plant,B=b.scope.world.plant;
 if(!same(A.cells,B.cells)||!same(A.sorts,B.sorts))return refused("state interpretation changed");
 const witnesses=[];
 for(const {command,state} of scope){
   if(!Object.hasOwn(b.scope.world.menus,command))return refused("command absent in revised menus",{command});
   const old=probabilities(a.lotteries(command,state)),next=probabilities(b.lotteries(command,state));
   if(!old.length||!next.length)return refused("command enabledness not retained",{command,state});
   const keys=[...new Set(old.flatMap(({law})=>[...law.keys()]))];
   const keysSet=new Set(keys),vertices=old.map(({law})=>keys.map(k=>law.get(k)??zero));
   for(const {name,law} of next){
     if([...law.keys()].some(k=>!keysSet.has(k)))return refused("joint outcome outside old support",{command,state,lottery:name});
     const result=hullMembership(vertices,keys.map(k=>law.get(k)??zero),budget);
     if(result.status!=="inside-hull")
       return qualifiedResult(result,"revised lottery not a mixture of old joint lotteries",{command,state,lottery:name});
     witnesses.push({command,state,lottery:name,mixture:result.columns.map((j,k)=>[old[j].name,show(result.weights[k])])});
   }
 }
 return {status:"matched",law:"local convex containment",witnesses,holds:null};
}
const vector=xs=>xs.map(parseRat);
const verts=box=>box.reduce((vs,[lo,hi])=>vs.flatMap(v=>[[...v,lo],[...v,hi]]),[[]]);
const axis=(n,j,sign)=>Array.from({length:n},(_,i)=>i===j?sign:"0");
const stripHolds=t=>({...t,flowInterface:{...t.flowInterface,holds:null}});
function affineDelta(previous,revised,x,d){
 return revised.matrix.map((r,i)=>r.reduce((sum,a,k)=>add(sum,mul(sub(a,previous.matrix[i][k]),x[k])),
   add(sub(revised.drift[i],previous.drift[i]),d[i])));
}
const exactMode=m=>({matrix:m.matrix.map(vector),drift:vector(m.drift),disturbances:m.disturbances.map(vector)});
function compareFlows(before,after,scope,commands,budget){
 const A=before.worldDescription,B=after.worldDescription;
 if(!same(A.grid,B.grid)||!same(stripHolds(before.target),stripHolds(after.target)))return refused("grid or sampled target changed");
 const a=elaborateSampledFlow(A,before.specification,before.target,before.initial);
 const b=elaborateSampledFlow(B,after.specification,after.target,after.initial);
 if(a.status!=="checked"||b.status!=="checked")return unresolved("checked sampled hold presentation");
 const binding=prepareTarget(b.target,commands);
 if(binding.status!=="checked")return binding;
 const holds=new Map(), modes=new Map(),witnesses=[];
 for(const name of commands){
   if(!Object.hasOwn(B.modes,name))return refused("mode absent in revised law",{command:name});
   const was=before.target.flowInterface.holds[name],now=after.target.flowInterface.holds[name];
   const oldTime=vector(was),newTime=vector(now);
   if(cmp(newTime[0],oldTime[0])<0n||cmp(newTime[1],oldTime[1])>0n)
     return refused("revised hold is not contained in the old hold",{command:name});
   holds.set(binding.resolved[name],now);
   modes.set(name,{old:exactMode(A.modes[name]),revised:exactMode(B.modes[name]),oracle:prepareAffineFlow(A.modes[name]),window:["0",was[1]]});
 }
 for(const {command,state} of scope){
   const {old,revised,oracle,window}=modes.get(command);
   const coords=state.cell.split(",").map(Number);
   const initial=verts(coords.map((i,j)=>A.grid[j].slice(i,i+2)));
   const box=[];
   for(let j=0;j<coords.length;j++){
     const high=oracle.supportWindow(initial,axis(coords.length,j,"1"),window,A.precision);
     const low=oracle.supportWindow(initial,axis(coords.length,j,"-1"),window,A.precision);
     if(high.status!=="bounded"||low.status!=="bounded")
       return unresolved("old whole-hold tube not certified",{command,cell:state.cell});
     box.push([neg(low.upper),high.upper]);
   }
   const contained=[];
   for(const x of verts(box))for(const d of revised.disturbances){
     if(budget.remaining--<=0)return unresolved("affine containment work budget",{command,cell:state.cell});
     const result=hullMembership(old.disturbances,affineDelta(old,revised,x,d),budget);
     if(result.status!=="inside-hull")
       return qualifiedResult(result,"revised drift lies outside certified old disturbance margin",{command,cell:state.cell});
     contained.push({indices:result.columns,weights:result.weights.map(show)});
   }
   witnesses.push({command,cell:state.cell,tube:box.map(pair=>pair.map(show)),disturbanceInclusion:contained});
 }
 return {status:"matched",law:"whole-hold disturbance inclusion",witnesses,holds};
}

// Fresh install only. The old verified support supplies a conservative
// report guard on the revised job, not an exact new report classification.
function checkNativeLawTransport(previous,revised,candidate){
 let before,after,artifact;
 try{
   before=structuredClone(previous);after=structuredClone(revised);
   artifact=structuredClone({image:candidate.image,receipt:candidate.receipt,claimed:candidate.claimed});
 }catch{return unresolved("expected data-only revised job and prior artifact");}
 const kind=before?.worldDescription?.kind;
 if(Object.hasOwn(before?.worldDescription??{},"runner")||Object.hasOwn(after?.worldDescription??{},"runner"))
   return unresolved("runner-law transport requires a boundary comparison");
 if(!["stochastic-authority","sampled-affine-flow"].includes(kind)||kind!==after?.worldDescription?.kind)
   return unresolved("matching native transport profiles");
 if(!same(before.specification,after.specification)||!same(before.initial,after.initial)||
    before.semantics!==after.semantics||before.interpretation!==after.interpretation)
   return refused("source, initial scope or intended interpretation changed");
 const prior=checkInstalled(before,artifact,{captureDelivery:true,captureNativeScope:true});
 if(prior.status!=="verified-relative-to-premises")return unresolved("old image not accepted",{verification:prior.status});
 const commands=Object.keys(artifact.receipt.deps).filter(k=>k.startsWith("target:")).map(k=>k.slice(7));
 if(["initial","mission",...commands.flatMap(k=>["world:"+k,"target:"+k])].some(k=>
    typeof after.premises?.[k]!=="string"||!after.premises[k].length))
   return unresolved("missing revised premise identities");
 const budget={remaining:16000};
 let result;
 try{
   const scope=distinctScope(prior.nativeScope);
   result=kind==="stochastic-authority"?compareMenus(before,after,scope,budget):compareFlows(before,after,scope,commands,budget);
 }catch(e){return unresolved("native law comparison unavailable",{detail:e.message});}
 if(result.status!=="matched")return result;
 return {status:"verified-native-law-transport",image:artifact.image,delivery:prior.delivery,holds:result.holds,
   lowerBound:prior.value,law:result.law,witnesses:result.witnesses};
}
export {checkNativeLawTransport};
