import assert from "node:assert/strict";
import {mkdtempSync,rmSync,writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {fileURLToPath} from "node:url";
import {spawnSync} from "node:child_process";
import {buildChecked,checkInstalled} from "./verify-installed.mjs";
import {installStream,installRestrictedStream} from "./installed-stream.mjs";

// Presentation/solver/runtime conformance over finite parametric laws.
function source(semantics,admitted,visible=true){
 const sense={read:{},parameters:{v:"D"},write:{},report:["intText",["parameter","v"]],patch:{}};
 const apply={read:{},parameters:{actual:"D",picked:"D"},write:{ok:"B"},report:"ack",
   patch:{ok:{value:["eq",["parameter","actual"],["parameter","picked"]]}}};
 const call=(name,arguments_,write)=>({read:{},write,law:{name,arguments:arguments_}});
 const model={semantics,sorts:{D:[0,1],B:[false,true]},cells:{ok:"B"},bind:{P:{ok:"ok"}},
   deterministicLaws:{sense,apply},parameterContext:{parameters:{a:"D",b:"D"},admitted,
     initialPopulation:"same-in-each-completion"},
   modules:{P:{sense:call("sense",{v:{parameter:"a"}},{}),
       zero:call("apply",{actual:{parameter:"b"},picked:0},{ok:"B"}),
       one:call("apply",{actual:{parameter:"b"},picked:1},{ok:"B"})}},
   sync:Object.fromEntries(["sense","zero","one"].map(name=>[name,{with:[["P",name]],report:"P"}]))};
 const weighted=semantics==="weighted",ok=["field","ok","bool"];
 const specification={procedure:{op:"seq",terms:[{op:"act",name:"sense"},{op:"choose",names:["zero","one"]}]},
   accept:weighted?true:ok,score:weighted?["indicator",ok]:0,floors:weighted?["1","2"]:["0","0"]};
 const target={ports:["sense","zero","one"].map(op=>({kind:"command",op,address:"port:"+op})),delivered:{
   sense:["0","1"].map(raw=>({raw,report:visible?raw:"*",delay:0})),
   zero:[{raw:"ack",report:"ack",delay:0}],one:[{raw:"ack",report:"ack",delay:0}]}};
 return {worldDescription:model,specification,target,semantics,interpretation:"exact",
   initial:[{x:{ok:false},w:1n,g:0},{x:{ok:false},w:2n,g:1}],
   premises:{initial:"populations",mission:"source",
     ...Object.fromEntries(["world","target"].flatMap(k=>["sense","zero","one"].map(n=>[k+":"+n,k+":"+n])))}};
}
for(const semantics of ["support","weighted"]){
 const contra=[{a:0,b:1},{a:1,b:0}], aligned=[{a:0,b:0},{a:1,b:1}];
 const old=source(semantics,contra), fresh=source(semantics,aligned);
 const image=buildChecked(old), revised=buildChecked(fresh);
 assert.equal(image.status,"emitted");
 assert.equal(revised.status,"emitted");
 assert.deepEqual(image.receipt.worldFamily.authoredFloors,semantics==="weighted"?["1","2"]:["0","0"]);
 assert.equal(image.receipt.worldFamily.groupsPerBinding,2);
 assert.deepEqual(image.claimed,semantics==="weighted"?["1","2","1","2"]:["0","0","0","0"]);
 assert.equal(checkInstalled(old,image).status,"verified-relative-to-premises");
 for(const m of contra){
    const stream=installStream(old,image);
    assert.deepEqual(stream.current(),{status:"command",address:"port:sense",step:0});
    assert.equal(stream.receive([String(m.a)]).address,m.b?"port:one":"port:zero");
    assert.deepEqual(stream.receive(["ack"]),{status:"done",steps:2});
 }
 assert.equal(buildChecked(source(semantics,contra,false)).status,"unrealizable-within-source");
 assert.equal(buildChecked(source(semantics,"all")).status,"unrealizable-within-source");
 assert.equal(checkInstalled(fresh,image).status,"stale-premises");
 const rebound=checkInstalled(fresh,{...image,receipt:revised.receipt});
 assert.equal(rebound.status,semantics==="weighted"?"threshold-failed":"invalid-image");
 const unknown=source(semantics,contra);
 unknown.worldDescription.modules.P.one.law.arguments.actual={parameter:"unknown"};
 assert.equal(buildChecked(unknown).holes[0].requires.sort,"declared model parameter");
 assert.equal(buildChecked(source(semantics,[])).status,"inconsistent-model-context");
 const populationChanged=structuredClone(old);populationChanged.initial[0].w=2n;
 assert.equal(checkInstalled(populationChanged,image).status,"stale-premises");
 const restricted=source(semantics,[contra[1]]);
 assert.equal(installStream(restricted,image).status,"stale-premises");
 const transferred=installRestrictedStream(old,restricted,image);
 assert.equal(transferred.status,"ready");
 assert.equal(transferred.retained,1);
 assert.deepEqual(transferred.value,semantics==="weighted"?["1","2"]:["0","0"]);
 assert.equal(transferred.current().address,"port:sense");
 assert.equal(transferred.receive(["1"]).address,"port:zero");
 assert.equal(transferred.receive(["ack"]).status,"done");
 const impossibleReport=installRestrictedStream(old,restricted,image);
 assert.equal(impossibleReport.receive(["0"]).status,"outside-contract");
 assert.equal(impossibleReport.current().status,"outside-contract");
 assert.equal(installRestrictedStream(old,source(semantics,"all"),image).status,"not-world-restriction");
 const wrongTarget=source(semantics,[contra[1]],false);
 assert.equal(installRestrictedStream(old,wrongTarget,image).status,"not-world-restriction");
 const forged=structuredClone(image);
 delete forged.image.rows[forged.image.start].exits['["0"]'];
 assert.equal(installRestrictedStream(old,restricted,forged).status,"prior-image-uncertified");
}
const dir=mkdtempSync(join(tmpdir(),"ss-parametric-"));
try{
 const job=join(dir,"job.json"),saved=join(dir,"image.json");
 const native=fileURLToPath(new URL("./portable.mjs",import.meta.url));
 const {premises,...data}=source("weighted",[{a:0,b:1},{a:1,b:0}]);
 const text=JSON.stringify(data,(_,v)=>typeof v==="bigint"?String(v):v);
 writeFileSync(job,text);
 const build=spawnSync(process.execPath,[native,"compile",job],{encoding:"utf8"});
 assert.equal(build.status,0,build.stderr+build.stdout);
 writeFileSync(saved,build.stdout);
 const check=spawnSync(process.execPath,[native,"check",job,saved],{encoding:"utf8"});
 assert.equal(check.status,0,check.stderr+check.stdout);
 assert.equal(JSON.parse(check.stdout).status,"verified-relative-to-premises");
}finally{rmSync(dir,{recursive:true,force:true});}
process.stdout.write("partial world interface contracts passed\n");
