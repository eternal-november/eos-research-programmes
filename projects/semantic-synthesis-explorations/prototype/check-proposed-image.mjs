import assert from "node:assert/strict";
import {mkdtempSync,rmSync,writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {fileURLToPath} from "node:url";
import {spawnSync} from "node:child_process";
import {checkInstalled,checkProposedImage} from "./verify-installed.mjs";
import {installStream} from "./installed-stream.mjs";
import {deferredBound} from "./edge-rules.mjs";

const path=(label)=>({start:0,rows:[
 {port:"p:1",exits:{[JSON.stringify([label])]:1}},{port:"p:2",exits:{'["Q"]':2}},{done:true}
]});
function input({semantics="support",mode="effect",answer=true,label="P"}={}){
 const queries=[];
 const scope={contract:"typed-bound",revision:"rev:1",before:[["x","x"]],after:[["x","x"]]};
 const ops={p:z=>[["p",{...z,x:{x:1}}]],
   q:z=>[["q",{...z,x:{x:2},...(mode==="effect"?{edgeEvidence:{size:deferredBound(()=>{
     queries.push(z.x.x);
     return answer?{operation:"q",measure:"size",contract:scope.contract,revision:scope.revision,
       at:[z.x.x,2],lo:1,hi:1}:null;
   })}}:{})}]]};
 const specification={procedure:{op:"seq",terms:[{op:"act",name:"p"},{op:"act",name:"q"}]},
   accept:["eq",["field","x","int"],2],score:semantics==="weighted"?["field","x","int"]:0,
   floors:semantics==="weighted"?["4"]:["0"],
   ...(mode==="effect"?{during:[{measure:"size",commands:["q"],relation:"sum-at-most",limit:1}]}:{})};
 const target={ports:[{kind:"command",op:"p",address:"p:1"},{kind:"command",op:"q",address:"p:2"}],
   delivered:{p:[{raw:"p",report:label,delay:0}],q:[{raw:"q",report:"Q",delay:0}]}};
 const raw={semantics,interpretation:"exact",initial:[{x:{x:0},w:2n,g:0}],specification,target,
   premises:{initial:"init",mission:"spec","world:p":"p","world:q":"q","target:p":"tp","target:q":"tq"}};
 if(mode==="effect")raw.world={ops,stateFields:{x:"int"},effectEvidence:{q:{size:scope}}};
 else raw.worldDescription={semantics,sorts:{D:[0,1,2]},cells:{x:"D"},bind:{M:{x:"x"}},
   modules:{M:Object.fromEntries(["p","q"].map((n,i)=>[n,{read:{},write:{x:"D"},scale:"1",
     cases:[{when:{},outcomes:[{label:n,patch:{x:i+1},mass:"1"}]}]}]))},
   sync:Object.fromEntries(["p","q"].map(n=>[n,{with:[["M",n]],report:"M"}]))};
 return {raw,queries};
}
{
 const {raw,queries}=input(), proposed=path("P");
 const checked=checkProposedImage(raw,proposed);
 assert.equal(checked.status,"emitted");
 assert.deepEqual(queries,[1]);
 proposed.rows[0].port="forged";
 assert.equal(checked.image.rows[0].port,"p:1");
 assert.equal(checkInstalled(raw,checked).status,"verified-relative-to-premises");
 const stream=installStream(raw,checked);
 assert.equal(stream.current().address,"p:1");
 assert.equal(stream.receive(["P"]).address,"p:2");
 assert.equal(stream.receive(["Q"]).status,"done");
 const absent=input({answer:false});
 const missing=checkProposedImage(absent.raw,path("P"));
 assert.equal(missing.status,"uncertified");
 assert.equal(missing.blocked[0].status,"missing-evidence");
 assert.equal(missing.blocked[0].obligation.operation,"q");
 assert.deepEqual(absent.queries,[1]);
 const changed=input({label:"P2"});
 const pending=checkProposedImage(changed.raw,path("P"));
 assert.equal(pending.status,"proposal-incomplete");
 assert.deepEqual(pending.holes[0].requires,{
    sort:"authored continuation at delivered report",pc:0,report:'["P2"]',
    authored:{stop:false,commands:["q"]},history:[{command:"p",port:"p:1",report:'["P2"]'}]
 });
 assert.deepEqual(changed.queries,[]);
 assert.equal(checkInstalled(changed.raw,checked).status,"stale-premises");
 assert.equal(checkProposedImage(raw,{...path("P"),claimed:["10"]}).status,"invalid-proposal");
 const unbound=input();
 delete unbound.raw.target.delivered.p;
 assert.equal(checkProposedImage(unbound.raw,path("P")).holes[0].requires.sort,"target-delivery-law");
}
{
 const {raw}=input({semantics:"weighted",mode:"table"});
 assert.deepEqual(checkProposedImage(raw,path("P")).claimed,["4"]);
 const dir=mkdtempSync(join(tmpdir(),"ss-propose-"));
 try{
   const job=join(dir,"job"),proposal=join(dir,"proposal"),image=join(dir,"image");
   const {premises,...portable}=raw;
   writeFileSync(job,JSON.stringify(portable,(_,v)=>typeof v==="bigint"?String(v):v));
   writeFileSync(proposal,JSON.stringify(path("P")));
   const main=fileURLToPath(new URL("./portable.mjs",import.meta.url));
   const accepted=spawnSync(process.execPath,[main,"accept",job,proposal],{encoding:"utf8"});
   assert.equal(accepted.status,0,accepted.stderr+accepted.stdout);
   writeFileSync(image,accepted.stdout);
   const installed=spawnSync(process.execPath,[main,"run",job,image],{
     input:'{"delivered":["P"]}\n{"delivered":["Q"]}\n',encoding:"utf8"});
   assert.equal(installed.status,0,installed.stderr+installed.stdout);
   assert.deepEqual(installed.stdout.trimEnd().split("\n").map(JSON.parse),[
     {status:"command",address:"p:1",step:0},{status:"command",address:"p:2",step:1},{status:"done",steps:2}
   ]);
 }finally{rmSync(dir,{recursive:true,force:true});}
}
process.stdout.write("controller proposal interface contracts passed\n");
