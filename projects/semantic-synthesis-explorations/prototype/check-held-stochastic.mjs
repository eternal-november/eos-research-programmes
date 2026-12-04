import assert from "node:assert/strict";
import {mkdtempSync,writeFileSync,rmSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {fileURLToPath} from "node:url";
import {spawnSync} from "node:child_process";
import {createHash} from "node:crypto";
import {synthesizeHeldStochastic as build,checkHeldStochastic as check,
  acceptHeldStochastic as accept,installHeldStochastic as install} from "./held-stochastic.mjs";

const clone=structuredClone,field=n=>["field",n,"bool"];
const tag=(r,s)=>JSON.stringify([JSON.stringify([r,s])]);

// Structural algebraic conformance: a joint lottery writes a retained bit
// and selects a held affine mode. Only the declared quantizer may reveal it.
// At the next cut, a fresh whole lottery can be selected using that bit.
function family(d,{axes=[0],flat=false}={}){
 const read=p=>({read:{},write:{bit:"B"},scale:String(d),cases:[{when:{},outcomes:[
   {label:"negative",patch:{bit:false},mass:String(p)},
   {label:"positive",patch:{bit:true},mass:String(d-p)}
 ]}]});
 const settled=(match,p)=>({read:{bit:"B"},write:{win:"B"},scale:String(d),cases:[false,true].map(bit=>{
   const n=bit===match?p:0;
   return {when:{bit},outcomes:[{label:"win",patch:{win:true},mass:String(n)},
     {label:"lose",patch:{win:false},mass:String(d-n)}]};
 })});
 const M={left:read(1),right:read(d-1),a:settled(false,d-2),b:settled(false,d-1),
   c:settled(true,d-2),e:settled(true,d-1),
   unchecked:{read:{},write:{win:"B"},scale:"1",cases:[{when:{},outcomes:[{label:"win",patch:{win:true},mass:"1"}]}]}};
 const plant={semantics:"weighted",sorts:{B:[false,true]},cells:{bit:"B",win:"B"},
   modules:{M},bind:{M:{bit:"bit",win:"win"}},
   sync:Object.fromEntries(Object.keys(M).map(op=>[op,{with:[["M",op]],report:"M"}]))};
 const menus={probe:["left","right"],first:flat?["a"]:["a","b"],second:flat?["c"]:["c","e"],unchecked:["unchecked"]};
 const shift=a=>({matrix:[["0","0"],["0","0"]],drift:[a,"0"],disturbances:[["0","0"]]});
 const flow={kind:"sampled-affine-flow",semantics:"support",precision:{order:3,segments:64},
   grid:[["-1","-1/4","-1/100","1/100","1/4","1"],["-2","-101/100","-99/100","0","99/100","101/100","2"]],
   modes:{neg:shift("-1/8"),pos:shift("1/16"),inA:shift("1/8"),inB:shift("-1/8"),
     outA:shift("-1/6"),outB:shift("1/6"),
     spike:{matrix:[["0","3"],["0","0"]],drift:["0","-2"],disturbances:[["0","0"]]}}};
 const byBit={negative:"neg",positive:"pos"},byA={win:"inA",lose:"outA"},byB={win:"inB",lose:"outB"};
 const branchModes=Object.fromEntries(Object.entries({left:byBit,right:byBit,a:byA,b:byA,c:byB,e:byB,
   unchecked:{win:"spike"}}).filter(([k])=>Object.values(menus).some(ms=>ms.includes(k))));
 const facets=b=>[{normal:["1","0"],bound:b},{normal:["-1","0"],bound:b}];
 const terminal=[{raw:"win",report:"ended",delay:0},{raw:"lose",report:"ended",delay:0}];
 const delivered={probe:["negative","positive"].map(raw=>({raw,report:"sampled",delay:0})),
   first:terminal,second:terminal,unchecked:terminal};
 return {kind:"held-affine-lotteries",
   world:{authority:"lottery-after-command-then-adversarial-hold",plant,menus,branchModes,flow},
   specification:{procedure:{op:"seq",terms:[{op:"act",name:"probe"},{op:"choose",names:["first","second","unchecked"]}]},
     accept:true,service:field("win"),floors:[String(d-2)+"/"+d],flowSafety:facets("1/2"),flowGoal:facets("1/4")},
   initial:[{x:{bit:false,win:false},cell:"2,4",g:0,w:"1"}],
   target:{ports:Object.keys(menus).map(op=>({kind:"command",address:"issue:"+op,op})),delivered,
     flowInterface:{sample:"at-hold-end",reportAxes:axes,holds:Object.fromEntries(Object.keys(flow.modes).map(op=>{
       const t=op==="pos"?"2":"1";return [op,[t,t]];
     }))}}};
}
const outcomes=[];
for(const d of [4,5,7]){
 const j=family(d),r=build(j);
 assert.equal(r.status,"held-stochastic-synthesized",JSON.stringify(r));
 const a=r.artifact,exists=check(j,a);
 assert.equal(exists.status,"verified-held-stochastic-image",JSON.stringify(exists));
 assert.deepEqual(exists.lower,[d===4?"1/2":String(d-2)+"/"+d]);
 assert.equal(check(j,{...a,lower:["1"]}).status,"incorrect-mixed-bound");
 for(const [report,elapsed,action,end] of [[1,"1","first",2],[3,"2","second",2]]){
   const m=install(j,a);assert.equal(m.current().address,"issue:probe");
   assert.equal(m.receive({report:"sampled",sample:[report],elapsed}).address,"issue:"+action);
   assert.equal(m.receive({report:"ended",sample:[end],elapsed:"1"}).status,"done");
 }
 // Each signal is plausible separately, but not in this same native branch.
 const incompatible=install(j,a);
 assert.equal(incompatible.receive({report:"sampled",sample:[1],elapsed:"2"}).status,"outside-held-stochastic-contract");
 const ready=a.image.rows[a.image.start],alt=clone(a.image);
 // Both checkers must consume the post-report decision of this image, not
 // a receipt referring to another policy. Cross the two actual exits.
 [alt.rows[alt.start].exits[tag("sampled",[1])],alt.rows[alt.start].exits[tag("sampled",[3])]]=
   [ready.exits[tag("sampled",[3])],ready.exits[tag("sampled",[1])]];
 assert.equal(check(j,{...a,image:alt}).status,"stale-mixed-image");
 const altered={...a,image:alt,imageDigest:createHash("sha256").update(JSON.stringify(alt)).digest("hex")};
 assert.notEqual(check(j,altered).status,"verified-held-stochastic-image");
 const spike=clone(a.image);
 spike.rows[ready.exits[tag("sampled",[3])]].port="issue:unchecked";
 // At v=1, this mode's x increment is 3t(1-t): zero at its end,
 // +3/4 internally. The original path is unsafe despite a safe endpoint.
 assert.equal(accept(j,spike).obligation,"sure-inter-cut-safety");
 const alias=family(d,{axes:[]});
 assert.equal(build(alias).status,"no-certified-held-stochastic-image");
 outcomes.push({denominator:d,weightedLower:exists.lower[0],candidateCount:r.candidates});
}
{
 const j=family(4,{flat:true}),a=build(j).artifact;
 assert.ok(a);
 // At a correct second decision both rows carry 1/2. Swap their flow
 // bindings: discrete and continuous marginals are unchanged, the
 // conjunction of winning and entering the flow region is not.
 const cross=clone(j);
 for(const name of ["a","c"]){
   const m=cross.world.branchModes[name];
   [m.win,m.lose]=[m.lose,m.win];
 }
 assert.equal(check(cross,a).status,"stale-mixed-source");
 assert.equal(accept(cross,a.image).status,"mixed-lower-floor-not-established");
 assert.equal(build(cross).status,"no-certified-held-stochastic-image");
}
if(process.argv.includes("--portable")){
 const d=mkdtempSync(join(tmpdir(),"mixed-held-"));
 try{
   const cli=fileURLToPath(new URL("./portable.mjs",import.meta.url)),j=join(d,"job.json"),i=join(d,"image.json");
   writeFileSync(j,JSON.stringify(family(4)));
   const call=(args,input)=>spawnSync(process.execPath,[cli,...args],{encoding:"utf8",input});
   const compiled=call(["compile",j]);assert.equal(compiled.status,0,compiled.stdout+compiled.stderr);
   writeFileSync(i,compiled.stdout);assert.equal(call(["check",j,i]).status,0);
   const input=[{report:"sampled",sample:[3],elapsed:"2"},{report:"ended",sample:[2],elapsed:"1"}].map(JSON.stringify).join("\n")+"\n";
   const ran=call(["run",j,i],input);assert.equal(ran.status,0,ran.stdout+ran.stderr);
   const states=ran.stdout.trim().split("\n").map(JSON.parse);
   assert.deepEqual(states.map(s=>s.status),["command","command","done"]);
   assert.equal(states[1].address,"issue:second");
   writeFileSync(j,JSON.stringify(family(4))+"\n");
   assert.equal(JSON.parse(call(["run",j,i],input).stdout).status,"stale-job");
 }finally{rmSync(d,{recursive:true,force:true});}
}
process.stdout.write(JSON.stringify({status:"held-stochastic-conformance-passed",outcomes})+"\n");
