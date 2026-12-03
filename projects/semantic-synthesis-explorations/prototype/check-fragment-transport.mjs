import assert from "node:assert/strict";
import {synthesizeFragmentTransport,chooseFragmentTransport} from "./fragment-transport.mjs";
import {buildChecked} from "./verify-installed.mjs";

// Contract checks over finite kernel presentations, not domain problems.
// An independent oracle sums the supplied integer laws by projected label.
function input(semantics,laws,order,{namespace="_",width=1}={}){
 const score=semantics==="weighted"?1:0, mass=semantics==="weighted"?6n:1n;
 const target={ports:[],delivered:{}}, ops={}, premises={initial:"entries",mission:"source"};
 const operation=(name,index,rows)=>{
   const operation=namespace+name+index;
   premises["world:"+operation]="law:"+JSON.stringify(rows);
   premises["target:"+operation]="delivery:"+namespace;
   target.ports.push({kind:"command",op:operation,address:"address:"+operation});
   target.delivered[operation]=rows===null?[{raw:"",report:null,delay:0}]:
     Object.keys(rows).map(s=>({raw:s,report:s,delay:0}));
   ops[operation]=z=>rows===null?[["",z]]:Object.entries(rows)
     .filter(([,p])=>p>0).map(([s,p])=>[s,{...z,w:semantics==="weighted"?BigInt(p):z.w}]);
   return operation;
 };
 const native=order.map(name=>operation(name,width-1,laws[name]));
 const terms=Array.from({length:width-1},(_,i)=>({op:"act",name:operation("prefix",i,null)}));
 terms.push(native.length===1?{op:"act",name:native[0]}:{op:"choose",names:native});
 return {world:{ops,stateFields:{x:"int"}},specification:{procedure:{op:"seq",terms},accept:true,score,floors:[String(score*Number(mass))]},
   target,semantics,interpretation:"exact",premises,initial:[{x:{x:0},g:0,w:mass}]};
}
const scope=(labels,packing="return")=>({entryPairs:[[0,0]],returnFields:["x"],
 nativeView:{packing,labels},referenceView:{packing,labels}});
for(const semantics of ["support","weighted"]){
 for(const labels of [["α","β"],["constructor","__proto__"],["\"","\\"]]){
   const [a,b]=labels,[x,y]=["x","y"];
   // Adjacent branches have the same standalone score. Only one native
   // witness preserves the authored cross-interface observation law.
   const base=semantics==="support"?{[a]:6}:{[a]:2,[b]:4};
   const alternate={[b]:6};
   const scope0=scope([[a,x],[b,y]]);
   const abstract=input(semantics,{v:base},["v"],{namespace:"upper:"});
   const native=input(semantics,{a:alternate,b:base},["a","b"],{namespace:"lower:",width:2});
   const out=synthesizeFragmentTransport(abstract,native,scope0);
   assert.equal(out.status,"ready",JSON.stringify(out));
   assert.equal(out.enumerated,2);
   assert.equal(out.selection,1);
   assert.match(out.current().address,/^address:lower:prefix/);
   const command=out.receive([]);
   assert.equal(command.address,"address:lower:b1");
   const final=out.receive([a]);
   assert.deepEqual(final,{status:"returned",observation:[x],steps:2});
   const cutView=synthesizeFragmentTransport(abstract,native,scope([[a,x],[b,y]],"cuts"));
   assert.equal(cutView.status,"no-certified-fragment");
   const outside=synthesizeFragmentTransport(abstract,native,scope0);
   assert.equal(outside.receive([a]).status,"outside-contract");
   const compiled=buildChecked(abstract);
   const picked=buildChecked(native);
   const mismatch=chooseFragmentTransport({input:abstract,artifact:compiled},native,[picked],scope0);
   assert.equal(mismatch.status,"no-certified-fragment");
   if(semantics==="weighted"){
     const defect=mismatch.rejected[0].checks[0];
     assert.deepEqual(defect.defect,{n:"1",d:"3"});
     assert.deepEqual(defect.witness.event,[[[y],[0]]]);
     assert.deepEqual(defect.witness.nativeMass,{n:"1",d:"1"});
     assert.deepEqual(defect.witness.referenceMass,{n:"2",d:"3"});
   }
   const image=structuredClone(picked);
   image.image.rows[image.image.start].port=Object.keys(native.world.ops)[0];
   const mutated=chooseFragmentTransport({input:abstract,artifact:compiled},native,[image],scope0);
   assert.equal(mutated.status,"no-certified-fragment");
   assert.notEqual(mutated.rejected[0].reason,mismatch.rejected[0].reason);
 }
}
// The two qualified entries share the same installed decision. Each
// candidate works on one entry, but neither works on both.
for(const semantics of ["support","weighted"]){
 const upper=input(semantics,{v:{a:6}},["v"],{namespace:"R:"});
 const near=input(semantics,{a:{a:6},b:{b:6}},["a","b"],{namespace:"N:"});
 function twoEntries(problem){
   problem.initial.push({...problem.initial[0],x:{x:1}});
   if(semantics==="weighted")problem.specification.floors=["12"];
 }
 twoEntries(upper);twoEntries(near);
 for(const op of Object.keys(near.world.ops)){
   const old=near.world.ops[op], designated=op.includes(":a")?"a":"b", other=designated==="a"?"b":"a";
   near.target.delivered[op].push({raw:other,report:other,delay:0});
   near.world.ops[op]=z=>old(z).map(([r,s])=>[z.x.x===1?other:r,s]);
 }
 const relation=scope([["a","a"],["b","b"]]);
 relation.entryPairs.push([1,1]);
 const found=synthesizeFragmentTransport(upper,near,relation);
 assert.equal(found.status,"no-certified-fragment");
 assert.equal(found.enumerated,2);
 assert.deepEqual(found.rejected.map(r=>r.entry??r.checks.find(c=>c.defect.n!=="0").entry),[1,0]);
}
process.stdout.write("fragment transport interface contracts passed\n");
