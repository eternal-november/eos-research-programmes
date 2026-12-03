import assert from "node:assert/strict";
import {buildChecked,checkInstalled} from "./verify-installed.mjs";
import {installStream} from "./installed-stream.mjs";

// Conformance over finite event laws. The host sees no unreported chain
// or plant choice; it sends a grant and reacts only at declared cuts.
function source(n,{cycle=false,unsafe=false}={}){
 const domain=Array.from({length:n+2},(_,i)=>i), event=(transition)=>({
   read:{x:"D"},write:{x:"D"},cases:domain.map(x=>{
     const r=transition(x);
     return r.length?{when:{x},outcomes:r.map(([label,y])=>({label,patch:{x:y}}))}:{when:{x},disabled:true};
   })
 });
 const worldDescription={semantics:"support",sorts:{D:domain},cells:{x:"D"},bind:{P:{x:"x"}},
   modules:{P:{u:event(x=>x<n?[["s",x+1],...(cycle&&x===n-1?[["s",0]]:[])]:[]),
     v:event(x=>x===0?[["v",n+1]]:[]),c:event(x=>x===n?[["c",n+1]]:[])}},
   sync:Object.fromEntries(["u","v","c"].map(e=>[e,{with:[["P",e]],report:"P"}]))};
 const eventProtocol={kind:"observation-gated-offers",boundary:"atomic-observation-handoff",
   automatic:["u","v"],grantable:["c"],observations:{
   u:[{raw:"s",observed:null}],v:[{raw:"v",observed:"V"}],c:[{raw:"c",observed:"C"}]}};
 const ports=[{kind:"offer",op:"empty",address:"grant:empty",events:[]},
   {kind:"offer",op:"complete",address:"grant:complete",events:["c"]}];
 const specification={procedure:{op:"choose",names:["empty","complete"]},
   accept:["eq",["field","x","int"],n+1],score:0,floors:["0"],
   ...(unsafe?{invariant:["not",["eq",["field","x","int"],n-1]]}:{})};
 return {worldDescription,specification,target:{eventProtocol,ports},semantics:"support",interpretation:"exact",
   initial:[{x:{x:0},w:1n,g:0}],premises:{initial:"init",mission:"source",
     "world:u":"native-u","world:v":"native-v","world:c":"native-c","target:empty":"empty-grant","target:complete":"one-grant"}};
}
for(const n of [2,3,5]){
 const input=source(n), artifact=buildChecked(input);
 assert.equal(artifact.status,"emitted",JSON.stringify(artifact));
 const verify=checkInstalled(input,artifact);assert.equal(verify.status,"verified-relative-to-premises");
 assert.deepEqual(Object.keys(artifact.image.rows[artifact.image.start].exits).sort(),['["C"]','["V"]']);
 for(const letter of ["C","V"]){
   const runtime=installStream(input,artifact);
   assert.equal(runtime.status,"ready");
   assert.deepEqual(runtime.current(),{status:"offer",address:"grant:complete",events:["c"],step:0});
   assert.deepEqual(runtime.receive([letter]),{status:"done",steps:1});
 }
 assert.equal(installStream(input,artifact).receive(["s"]).status,"outside-contract");
 const corrupt=structuredClone(artifact);delete corrupt.image.rows[corrupt.image.start].exits['["V"]'];
 assert.equal(installStream(input,corrupt).status,"invalid-image");
 const cycle=buildChecked(source(n,{cycle:true}));
 assert.equal(cycle.status,"uncertified");
 assert.ok(cycle.blocked.some(x=>x.obligation.sort==="admitted silent divergence"));
 const unsafe=buildChecked(source(n,{unsafe:true}));
 assert.equal(unsafe.status,"uncertified");
 assert.ok(unsafe.blocked.some(x=>x.obligation.sort==="intermediate invariant violated"));
 const omitted=source(n);omitted.target.eventProtocol.automatic.pop();
 assert.equal(buildChecked(omitted).status,"invalid-target");
 const illegal=source(n);illegal.target.ports[0].events.push("u");
 assert.equal(buildChecked(illegal).status,"invalid-target");
}
process.stdout.write("offer target interface contracts passed\n");
