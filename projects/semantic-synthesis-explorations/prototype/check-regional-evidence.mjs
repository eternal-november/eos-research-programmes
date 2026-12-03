import assert from "node:assert/strict";
import {buildChecked,checkInstalled} from "./verify-installed.mjs";
import {installStream} from "./installed-stream.mjs";

// Proof-producing conformance adapter, not an interpreter of controller
// intent. Search only for sum-of-two-row contradictions in the supplied
// proof basis. The checker does not use this search algorithm.
const fraction=s=>{const [n,d="1"]=s.split("/").map(BigInt);return [n,BigInt(d)];};
function opposite(a,b){const [n,d]=fraction(a),[m,k]=fraction(b);return n*k+m*d===0n;}
function negativeSum(a,b){const [n,d]=fraction(a),[m,k]=fraction(b);return n*k+m*d<0n;}
function contradictionPairs(query){
 return query.regional.flatMap(({path,rows})=>{
   for(const [i,a] of rows.entries())for(const [j,b] of rows.entries()){
     if(i>=j)continue;
     if(a.normal.every((c,k)=>opposite(c,b.normal[k]))&&negativeSum(a.bound,b.bound))
       return [{path,weights:rows.map((_,k)=>k===i||k===j?"1":"0")}];
   }
   return [];
 });
}
function input(dimension,{proof="search",overlap=false}={}){
 const variables=Array.from({length:dimension},(_,i)=>"r"+i).sort();
 const positive=variables.map(()=>"1"),negative=variables.map(()=>"-1");
 const leaf=(label,ok)=>({outcome:{label,patch:{ok}}});
 const provider={revision:"affine:1",semantics:"support",
   read:Object.fromEntries(variables.map(k=>[k,"closed-real-interval"])),write:{ok:"bool"},
   projectOutcomes(query){
     let exclude=proof==="search"?contradictionPairs(query):[];
     if(proof==="forged"){
       const branch=query.regional.find(x=>x.path==="LL");
       exclude=[{path:"LL",weights:branch.rows.map(()=>"0")}];
     }
     return {status:"certified-cover",query,exclude};
   }};
 const law={variables,cover:{normal:positive,bound:"1",le:{
   normal:negative,bound:overlap?"-1":"-2",le:leaf("bad",false),ge:leaf("L",true)
 },ge:leaf("R",true)}};
 const read=Object.fromEntries(variables.map(k=>[k,"Interval"]));
 const worldDescription={semantics:"support",sorts:{B:[false,true],Interval:{domain:"closed-real-interval"}},
   cells:{...read,ok:"B"},bind:{C:Object.fromEntries([...variables,"ok"].map(k=>[k,k]))},
   modules:{C:{apply:{read,write:{ok:"B"},provider:{id:"proof",revision:"affine:1",mode:"proof-regional-support"},regionalLaw:law}}},
   sync:{apply:{with:[["C","apply"]],report:"C"}}};
 return {worldDescription,worldProviders:new Map([["proof",provider]]),semantics:"support",interpretation:"outer",
   initial:[{x:{...Object.fromEntries(variables.map(k=>[k,[0,2]])),ok:false},g:0,w:1n}],
   specification:{procedure:{op:"act",name:"apply"},accept:["field","ok","bool"],score:0,floors:["0"]},
   target:{ports:[{op:"apply",kind:"command",address:"port:apply"}],
     delivered:{apply:["bad","L","R"].map(raw=>({raw,report:raw,delay:0}))}},
   premises:{initial:"box",mission:"authored","world:apply":"declared-cover","target:apply":"delivery"}};
}
for(const n of [2,3,4]){
 const raw=input(n),artifact=buildChecked(raw);
 assert.equal(artifact.status,"emitted");
 assert.deepEqual(artifact.receipt.projection.providers,[{component:"C",operation:"apply",mode:"checked-affine-cover"}]);
 assert.equal(checkInstalled(raw,artifact).status,"verified-relative-to-premises");
 for(const r of ["L","R"]){
   const stream=installStream(raw,artifact);
   assert.equal(stream.current().address,"port:apply");
   assert.equal(stream.receive([r]).status,"done");
 }
 const unpruned=buildChecked(input(n,{proof:"none"}));
 assert.equal(unpruned.status,"uncertified");
 const fake=buildChecked(input(n,{proof:"forged"}));
 assert.equal(fake.status,"unresolved");
 assert.equal(fake.holes[0].requires.sort,"checked regional outcome certificate");
 const touching=input(n,{overlap:true});
 assert.equal(buildChecked(touching).status,"uncertified");
 assert.equal(checkInstalled(touching,artifact).status,"stale-premises");
}
// A dyadic lower endpoint is part of the actual proof basis. Closing
// the interval at the split makes the same omitted leaf feasible.
{
 const raw=input(2);
 const law=raw.worldDescription.modules.C.apply.regionalLaw;
 law.cover={normal:["1","0"],bound:"0",
   le:{outcome:{label:"bad",patch:{ok:false}}},ge:{outcome:{label:"R",patch:{ok:true}}}};
 raw.initial[0].x.r0=[0.125,0.5];
 assert.equal(buildChecked(raw).status,"emitted");
 raw.initial[0].x.r0=[0,0.5];
 assert.equal(buildChecked(raw).status,"uncertified");
}
process.stdout.write("regional outcome certificate interface contracts passed\n");
