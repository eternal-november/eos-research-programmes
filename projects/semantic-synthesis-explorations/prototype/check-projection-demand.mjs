import assert from "node:assert/strict";
import {buildChecked,checkInstalled} from "./verify-installed.mjs";
import {installStream} from "./installed-stream.mjs";
import {deriveInstalledFragment} from "./fragment-law.mjs";

// Interface conformance against a regional analysis. Its answer depends
// only on local inputs and the demanded projection, never on the source.
function input({consume=false,hidden=false,stale=false,split=false,eager=false,threshold=0}={}){
 const calls=[];
 const regional={revision:"model:1",semantics:"support",read:{interval:"closed-real-interval"},write:{a:"bool",b:"bool"},
   projectOutcomes(query){
     calls.push(structuredClone(query));
     const [[,[lo,hi]]]=query.inputs, output=[];
     const add=value=>{const actual={a:value,b:true};
       output.push({label:value?"true":"false",patch:Object.fromEntries(query.outputs.map(k=>[k,actual[k]]))});};
     if(lo<threshold)add(false);
     if(hi>=threshold)add(true);
     const outcomes=split?output.flatMap(s=>output.map(r=>({label:r.label,patch:s.patch}))):output;
     return {status:"covered",query:stale?{...query,revision:"model:0"}:query,outcomes};
   }};
 if(eager)regional.run=data=>regional.projectOutcomes({inputs:[["interval",data.interval]],outputs:["a","b"]}).outcomes;
 const stopFor=value=>({read:{x:"B"},write:{},cases:[false,true].map(x=>x===value?
   {when:{x},outcomes:[{label:"done",patch:{}}]}:{when:{x},disabled:true})});
 const worldDescription={semantics:"support",sorts:{B:[false,true],R:{domain:"closed-real-interval"}},
   cells:{range:"R",first:"B",second:"B"},bind:{A:{interval:"range",a:"first",b:"second"},B:{x:"first"}},
   modules:{A:{observe:{read:{interval:"R"},write:{a:"B",b:"B"},
     provider:{id:"regional",revision:"model:1",...(eager?{}:{mode:"projected-support"})}}},
     B:{zero:stopFor(false),one:stopFor(true)}},
   sync:{observe:{with:[["A","observe"]],report:"A"},zero:{with:[["B","zero"]],report:"B"},one:{with:[["B","one"]],report:"B"}}};
 const terms=[{op:"act",name:"observe"},...(consume?[{op:"choose",names:["zero","one"]}]:[])];
 const specification={procedure:{op:"seq",terms},accept:true,score:0,floors:["0"]};
 const target={ports:["observe","zero","one"].map(op=>({op,address:"port:"+op,kind:"command"})),delivered:{
   observe:["false","true"].map(raw=>({raw,report:hidden?"shared":raw,delay:0})),
   zero:[{raw:"done",report:"done",delay:0}],one:[{raw:"done",report:"done",delay:0}]}};
 const premises={initial:"region",mission:"authored",
   ...Object.fromEntries(["world","target"].flatMap(k=>["observe","zero","one"].map(op=>[k+":"+op,k+":"+op])))};
 return {calls,raw:{worldDescription,specification,target,premises,worldProviders:new Map([["regional",regional]]),
   initial:[{x:{range:[threshold-0.25,threshold+0.25],first:false,second:false},g:0,w:1n}],
   semantics:"support",interpretation:"outer"}};
}
for(const threshold of [-1.25,0,2.75]){
 const short=input({threshold}), long=input({threshold,consume:true});
 const plain=buildChecked(short.raw);
 assert.equal(plain.status,"emitted");assert.ok(short.calls.length);
 assert.ok(short.calls.every(q=>q.outputs.length===0));
 const chosen=buildChecked(long.raw);
 assert.equal(chosen.status,"emitted");assert.ok(long.calls.length);
 assert.ok(long.calls.every(q=>q.outputs.length===1&&q.outputs[0]==="a"&&q.view==="joint-raw-report-and-patch"));
 assert.deepEqual(chosen.receipt.projection.retained,["first","range"]);
 const full=input({threshold,consume:true,eager:true});
 const eager=buildChecked(full.raw);
 assert.equal(eager.status,"emitted");
 assert.deepEqual(chosen.image,eager.image);
 assert.ok(full.calls.every(q=>q.outputs.length===2));
 assert.equal(checkInstalled(long.raw,chosen).status,"verified-relative-to-premises");
 for(const r of ["false","true"]){
   const stream=installStream(long.raw,chosen);
   assert.equal(stream.current().address,"port:observe");
   assert.equal(stream.receive([r]).address,r==="false"?"port:zero":"port:one");
   assert.equal(stream.receive(["done"]).status,"done");
 }
 assert.equal(deriveInstalledFragment(long.raw,chosen).status,"unresolved");
 const hidden=input({threshold,consume:true,hidden:true});
 assert.equal(buildChecked(hidden.raw).status,"uncertified");
 const split=input({threshold,consume:true,split:true});
 assert.equal(buildChecked(split.raw).status,"uncertified");
 const stale=input({threshold,consume:true,stale:true});
 const no=buildChecked(stale.raw);
 assert.equal(no.status,"unresolved");
 assert.equal(no.holes[0].requires.sort,"qualified projected outcome law");
 assert.deepEqual(no.holes[0].requires.outputs,["a"]);
 const wrong={...long.raw,interpretation:"exact"};
 assert.equal(buildChecked(wrong).status,"unresolved");
}
process.stdout.write("projection demand interface contracts passed\n");
