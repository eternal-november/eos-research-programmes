import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {mkdtempSync,writeFileSync,rmSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {fileURLToPath} from "node:url";
import {spawnSync} from "node:child_process";
import {checkOpenAssembly} from "./open-assembly.mjs";
import {deriveOpenRunnerSummary as derive,replayOpenRunnerSummary as replay,compileOpenRunnerAssembly as build,
 checkOpenRunnerAssembly as check,installOpenRunnerAssembly as install} from "./open-runner-summary.mjs";

const clone=structuredClone,hash=x=>createHash("sha256").update(JSON.stringify(x)).digest("hex");
const row=(command,after,on,final=false)=>({command,after,on,final});
const bit=k=>["field",k,"bool"];
function family(n,u,{changed=false,lateOnly=false}={}){
 const D=Array.from({length:n},(_,i)=>i),S=Array.from({length:u},(_,i)=>i);
 const P={begin:{read:{},write:{},cases:[{when:{},outcomes:[{label:"invoked",patch:{}}]}]},
   publish:{read:{seed:"D"},write:{reg:"D"},cases:D.map(seed=>({when:{seed},outcomes:S.map(j=>({
     label:"emit:"+seed+":"+j,patch:{reg:(seed+(changed?1:0))%n}}))}))},
   settle:{read:{},write:{reg:"D"},cases:[{when:{},outcomes:[{label:"return",patch:{reg:0}}]}]}};
 for(const k of D)P["take:"+k]={read:{reg:"D"},write:{ok:"B",took:"B"},cases:D.map(reg=>({
   when:{reg},outcomes:[{label:"used",patch:{ok:reg===k,took:true}}]}))};
 const worldDescription={semantics:"support",sorts:{D,B:[false,true]},cells:{seed:"D",reg:"D",ok:"B",took:"B"},
   modules:{P},bind:{P:{seed:"seed",reg:"reg",ok:"ok",took:"took"}},
   sync:Object.fromEntries(Object.keys(P).map(k=>[k,{with:[["P",k]],report:"P"}]))};
 const port=(xs,prefix)=>Object.fromEntries(xs.map(op=>[op,prefix+op]));
 const target={actors:[{id:"upper",ports:port(["begin",...D.map(k=>"take:"+k)],"u:")},
   {id:"runner",ports:port(["publish","settle"],"l:")}],
   protocol:{start:0,rows:[
     {grants:{upper:1},events:[]},{grants:{runner:2},events:[]},
     {grants:lateOnly?{runner:4}:{upper:3,runner:4},events:[]},
     {grants:{runner:5},events:[]},{grants:{upper:5},events:[]},{grants:{},events:[]}
   ]},delivery:{
     begin:[{raw:"invoked",alternatives:[[{actor:"runner",report:"invoke",delay:0}]]}],
     publish:D.flatMap(k=>S.map(j=>({raw:"emit:"+k+":"+j,alternatives:[[
       {actor:"upper",report:"cut:"+k,delay:0},{actor:"runner",report:"scratch:"+j,delay:0}
     ]]}))),
     settle:[{raw:"return",alternatives:[[{actor:"upper",report:"return",delay:0}]]}],
     ...Object.fromEntries(D.map(k=>["take:"+k,[{raw:"used",alternatives:[[]]}]]))
   }};
 const initial=D.map(seed=>({x:{seed,reg:0,ok:true,took:false},delivered:[[],[]]}));
 const assembly={kind:"open-controller-assembly",worldDescription,target,initial,
   specification:{invariant:bit("ok"),accept:bit("took"),completion:"sure"}};
 const L=["invoke",...S.map(s=>"scratch:"+s)],on=(self,over={})=>Object.fromEntries(
   L.map(x=>[x,Object.hasOwn(over,x)?over[x]:self]));
 const last=3+u,prog={start:0,rows:[
   row(null,null,on(0,{invoke:1})),row("publish",2,on(1)),
   row(null,null,on(2,Object.fromEntries(S.map(i=>["scratch:"+i,3+i])))),
   ...S.map(i=>row("settle",last,on(3+i))),row(null,null,on(last),true)
 ]};
 const ret=2+n,end=3+n,arrivals=Object.fromEntries([...D.map(k=>["cut:"+k,[2+k]]),["return",[ret]]]);
 const takes=D.map(k=>({command:"take:"+k,after:end}));
 const sk=(final,issues,reports)=>({final,issues,reports});
 const upperSketch={kind:"open-local-sketch/v1",actors:{upper:{start:0,rows:[
   sk(false,[{command:"begin",after:1}],arrivals),
   sk(false,[{command:null,after:null}],arrivals),
   ...[...D,ret].map(()=>sk(false,takes,arrivals)),
   sk(true,[{command:null,after:null}],Object.fromEntries(Object.keys(arrivals).map(k=>[k,[end]])))
 ]}}};
 return {kind:"open-runner-assembly",assembly,runner:{actor:"runner",program:prog},upperSketch,summary:null};
}
function enact(j,a,k,priv,{late=false,changed=false}={}){
 const s=install(j,a);assert.equal(s.status,"ready",JSON.stringify(s));
 s.initialize([[],[]]);
 assert.equal(s.begin("grant","upper").address,"u:begin");s.receive([[],["invoke"]]);
 assert.equal(s.begin("grant","runner").address,"l:publish");s.receive([["cut:"+k],["scratch:"+priv]]);
 const finish=()=>{assert.equal(s.begin("grant","runner").address,"l:settle");s.receive([["return"],[]]);};
 if(late)finish();
 const expected=late?0:(k+(changed?1:0))%j.assembly.initial.length;
 assert.equal(s.begin("grant","upper").address,"u:take:"+expected);
 s.receive([[],[]]);
 if(!late)finish();
 assert.deepEqual(s.current(),{status:"done",steps:4});
}
const sizes=[];
for(const [n,u] of [[2,2],[3,3]]){
 const j=family(n,u),r=derive(j.assembly,j.runner);
 assert.equal(r.status,"derived-open-runner-summary",JSON.stringify(r));
 const s=r.summary;
 assert.equal(r.sourceRows,4+u);
 assert.equal(r.summaryRows,5);
 // All private scratch distinctions are genuinely reachable and summarized
 // in one class; no primitive or completed cut was removed.
 assert.equal(new Set(s.pi.slice(3,3+u)).size,1);
 assert.equal(replay(j.assembly,j.runner,s).status,"verified-open-runner-summary");
 const returningOnly=clone(s);
 returningOnly.program.rows[returningOnly.pi[1]].command="settle";
 assert.equal(replay(j.assembly,j.runner,returningOnly).status,"invalid-open-runner-summary");
 j.summary=s;
 const out=build(j);
 assert.equal(out.status,"open-runner-assembly-compiled",JSON.stringify(out));
 assert.equal(out.summaryProduct.maxSteps,4);assert.equal(out.nativeProduct.maxSteps,4);
 assert.ok(out.summaryProduct.states<out.nativeProduct.states,JSON.stringify(out));
 const a=out.artifact,quotientImage=clone(a.image);quotientImage.actors.runner=s.program;
 assert.deepEqual(a.image.actors.runner,j.runner.program);
 assert.equal(checkOpenAssembly(j.assembly,quotientImage).states,out.summaryProduct.states);
 assert.equal(check(j,a).status,"verified-open-runner-image");
 for(let k=0;k<n;k++)for(let priv=0;priv<u;priv++)for(const late of [false,true])enact(j,a,k,priv,{late});
 const substituted={...a,image:quotientImage,imageDigest:hash(quotientImage)};
 assert.equal(check(j,substituted).status,"different-original-lower-runner");
 const outside=clone(a.image);outside.actors.upper.rows[2].command=null;outside.actors.upper.rows[2].after=null;
 assert.equal(check(j,{...a,image:outside,imageDigest:hash(outside)}).status,"open-assembly-image-outside-sketch");
 // Reuse the same checked summary in a differently scheduled context.
 const restricted=family(n,u,{lateOnly:true});restricted.summary=s;
 const late=build(restricted);assert.equal(late.status,"open-runner-assembly-compiled");enact(restricted,late.artifact,0,0,{late:true});
 // Preserve final return and both addressed report alphabets, but change
 // the actual interim shared effect. The source proof and original gate
 // independently discriminate the two situations.
 const change=family(n,u,{changed:true});change.summary=s;
 assert.equal(build(change).status,"stale-open-runner-summary");
 const fresh=derive(change.assembly,change.runner);
 change.summary=fresh.summary;
 const rebound={...a,source:hash(change),summary:fresh.summary};
 const refuted=check(change,rebound);
 assert.equal(refuted.status,"open-runner-native-refuted",JSON.stringify(refuted));
 assert.equal(refuted.native.reason,"cut invariant violated");
 assert.ok(refuted.native.witness.trace.some(x=>x.operation==="publish"));
 assert.ok(refuted.native.witness.trace.some(x=>x.operation.startsWith("take:")));
 const next=build(change);assert.equal(next.status,"open-runner-assembly-compiled",JSON.stringify(next));
 enact(change,next.artifact,0,0,{changed:true});
 sizes.push({register:n,privateReplies:u,nativeStates:out.nativeProduct.states,summaryStates:out.summaryProduct.states,cuts:4});
}
if(process.argv.includes("--portable")){
 const dir=mkdtempSync(join(tmpdir(),"ss-open-runner-"));
 try{
   const cli=fileURLToPath(new URL("./portable.mjs",import.meta.url)),j=join(dir,"job.json"),a=join(dir,"artifact.json");
   const jdata=family(2,2);writeFileSync(j,JSON.stringify(jdata));
   const call=(args,input)=>spawnSync(process.execPath,[cli,...args],{encoding:"utf8",input});
   const compiled=call(["compile",j]);assert.equal(compiled.status,0,compiled.stdout+compiled.stderr);
   writeFileSync(a,compiled.stdout);assert.equal(call(["check",j,a]).status,0);
   const trace=[{initial:[[],[]]},{grant:"upper"},{delivered:[[],["invoke"]]},
     {grant:"runner"},{delivered:[["cut:1"],["scratch:1"]]},
     {grant:"upper"},{delivered:[[],[]]},{grant:"runner"},{delivered:[["return"],[]]}]
     .map(JSON.stringify).join("\n")+"\n";
   const ran=call(["run",j,a],trace);assert.equal(ran.status,0,ran.stdout+ran.stderr);
   const states=ran.stdout.trim().split("\n").map(JSON.parse);
   assert.deepEqual(states.filter(x=>x.status==="command").map(x=>x.address),["u:begin","l:publish","u:take:1","l:settle"]);
   assert.deepEqual(states.at(-1),{status:"done",steps:4});
   writeFileSync(j,JSON.stringify(jdata)+"\n");
   assert.equal(JSON.parse(call(["run",j,a],trace).stdout).status,"stale-job");
 }finally{rmSync(dir,{recursive:true,force:true});}
}
process.stdout.write(JSON.stringify({status:"open-runner-conformance-passed",sizes})+"\n");
