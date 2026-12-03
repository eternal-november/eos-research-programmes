import assert from "node:assert/strict";
import {buildChecked,checkInstalled} from "./verify-installed.mjs";

// Conformance family for finite joint laws, not a domain model. Uniform
// rotations preserve each component marginal. They do not necessarily
// preserve the synchronously assembled joint law.
function input(m,semantics,share){
 const base=Array.from({length:m},(_,i)=>i), weighted=semantics==="weighted";
 const draw=()=>weighted?{sort:"D",scale:String(m),weights:base.map(value=>({value,mass:"1"}))}:
   {sort:"D",values:base};
 const make=(read,write,cases)=>({read,write,sample:["r","D"],scale:"1",cases});
 const worldDescription={semantics,sorts:{D:base},cells:{h:"D",x:"D",y:"D"},
   bind:{L:{x:"x"},R:{h:"h",y:"y"}},
   modules:{
     L:{go:make({}, {x:"D"},base.map(r=>({when:{r},outcomes:[{label:"ack",patch:{x:r},mass:"1"}]})))},
     R:{go:make({h:"D"}, {y:"D"},base.flatMap(h=>base.map(r=>({when:{h,r},outcomes:[{label:"ack",patch:{y:(r+h)%m},mass:"1"}]}))))}
   },
   sync:{joint:{with:[["L","go","u"],["R","go",share?"u":"v"]],report:"L",joint:"named-draw-product",
     draws:share?{u:draw()}:{u:draw(),v:draw()}}}};
 const score=weighted?["indicator",["eq",["field","x","int"],["field","y","int"]]]:0;
 return {worldDescription,semantics,interpretation:"exact",
   specification:{procedure:{op:"act",name:"joint"},accept:true,score,floors:["0"]},
   target:{ports:[{kind:"command",op:"joint",address:"address:joint"}],
     delivered:{joint:[{raw:"ack",report:"delivered",delay:0}]}},
   initial:base.map(h=>({x:{h,x:0,y:0},g:0,w:weighted?BigInt(m*m):1n})),
   premises:{initial:"initial",mission:"authored","world:joint":"joint-world","target:joint":"target-delivery"}};
}
for(const m of [2,3,4])for(const semantics of ["support","weighted"]){
 const independent=input(m,semantics,false);
 const baseline=buildChecked(independent);
 assert.equal(baseline.status,"emitted");
 const view=buildChecked(independent,{worldView:{retain:["x","y"]}});
 assert.equal(view.status,"emitted",JSON.stringify(view));
 assert.equal(view.worldView.states,m**3);
 assert.equal(view.worldView.classes,m**2);
 assert.deepEqual(baseline.claimed,view.claimed);
 assert.equal(checkInstalled(independent,view).status,"verified-relative-to-premises");
 assert.equal(view.claimed[0],semantics==="weighted"?String(m*m):"0");
 const coupled=input(m,semantics,true);
 const direct=buildChecked(coupled);
 assert.equal(direct.status,"emitted");
 const refused=buildChecked(coupled,{worldView:{retain:["x","y"]}});
 assert.equal(refused.status,"incompatible-world-view");
 assert.equal(refused.operation,"joint");
 assert.equal(refused.witness[0].x,refused.witness[1].x);
 assert.notEqual(refused.witness[0].h,refused.witness[1].h);
 assert.equal(checkInstalled(coupled,view).status,"stale-premises");
 const limited=buildChecked(independent,{worldView:{retain:["x","y"],maxStates:m**3-1}});
 assert.equal(limited.status,"unresolved");
 const lost={...independent,specification:{...independent.specification,invariant:["eq",["field","h","int"],["field","h","int"]]}};
 assert.deepEqual(buildChecked(lost,{worldView:{retain:["x","y"]}}).holes,[{requires:{sort:"retained source field",field:"h"}}]);
}
if(process.argv.includes("--bounded-table")){
 const {solveSMTTable}=await import("./solve-smt2.mjs");
 for(const m of [2,3,4]){
   const data=input(m,"support",false);
   data.target={...data.target,rowSemantics:"admitted-delivery",maxRows:2};
   const normal=buildChecked(data,{solveTable:solveSMTTable});
   const view=buildChecked(data,{solveTable:solveSMTTable,worldView:{retain:["x","y"]}});
   assert.equal(normal.status,"emitted");
   assert.equal(view.status,"emitted",JSON.stringify(view));
   assert.ok(view.metrics.contexts<normal.metrics.contexts);
   assert.equal(checkInstalled(data,view).status,"verified-relative-to-premises");
   const changed=input(m,"support",true);
   changed.target=data.target;
   assert.equal(buildChecked(changed,{solveTable:solveSMTTable,worldView:{retain:["x","y"]}}).status,"incompatible-world-view");
 }
}
process.stdout.write("joint world view interface contracts passed\n");
