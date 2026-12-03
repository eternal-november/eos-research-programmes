import {buildValidated,validateEmitted} from "./validated-build.mjs";
import {buildChecked} from "./verify-installed.mjs";
import {advance} from "./core.mjs";

// Published 3-position, 3-color black-and-white Mastermind. Two probes,
// then an explicit declaration; no continuation is supplied with the tables.
const colors=["a","b","c"];
const codes=colors.flatMap(a=>colors.flatMap(b=>colors.map(c=>a+b+c)));
const allStages=["first","second","third","declare"];
const plan=probes=>[...allStages.slice(0,probes),"declare"];
const product=(a,b)=>a.flatMap(x=>b.map(y=>[x,y]));
const ports=product(allStages,codes).map(([s,c])=>({op:s+":"+c,address:s+"/"+c,kind:"command"}));
function tableReply(secret,guess){
 const otherSecret=[],otherGuess=[];let black=0,white=0;
 for(let i=0;i<3;i++)if(secret[i]===guess[i])black++;else{
  otherSecret.push(secret[i]);otherGuess.push(guess[i]);
 }
 for(const color of otherGuess){const i=otherSecret.indexOf(color);if(i>=0){otherSecret.splice(i,1);white++;}}
 return black+":"+white;
}
const makeCases=g=>codes.map(secret=>({when:{secret},outcomes:[{
  mass:"1",label:tableReply(secret,g),patch:{correct:secret===g}
}]}));
const worldDescription={
 semantics:"weighted",sorts:{code:codes,flag:[false,true]},cells:{secret:"code",correct:"flag"},
 modules:{game:Object.fromEntries(codes.map(g=>[g,{read:{secret:"code"},write:{correct:"flag"},scale:"1",cases:makeCases(g)}]))},
 bind:{game:{secret:"secret",correct:"correct"}},
 sync:Object.fromEntries(product(allStages,codes).map(([s,g])=>[s+":"+g,{with:[["game",g]],report:s==="declare"?null:"game"}]))
};
function inputs(blank,floor,probes=2){
 const delivered=Object.fromEntries(product(allStages,codes).map(([s,g])=>{
  const labels=s==="declare"?["ack"]:[...new Set(codes.map(secret=>tableReply(secret,g)))];
  return [s+":"+g,labels.map(raw=>({raw,report:blank&&s==="first"?"blank":raw,delay:0}))];
 }));
 const premises=Object.fromEntries(["initial","mission",...ports.flatMap(({op})=>["world:"+op,"target:"+op])].map(p=>[p,"mastermind/3x3/"+p]));
 return {worldDescription,initial:codes.map(secret=>({g:0,w:1n,x:{secret,correct:false}})),
  semantics:"weighted",interpretation:"exact",target:{ports,delivered},premises,
  specification:{procedure:{op:"seq",terms:plan(probes).map(s=>({op:"choose",names:codes.map(c=>s+":"+c)}))},
   accept:true,score:["indicator",["field","correct","bool"]],floors:[String(floor)]}};
}

// A separate evaluator of the original rules. The total number of matching
// colors is the sum of multiplicity minima, not a lookup in the model table.
function originalReply(secret,guess){
 const black=Array.from(secret).filter((a,i)=>a===guess[i]).length;
 const count=(s,a)=>Array.from(s).filter(c=>c===a).length;
 const total=colors.reduce((n,a)=>n+Math.min(count(secret,a),count(guess,a)),0);
 return black+":"+(total-black);
}
function direct(probes,blank,answer=originalReply){
 const cache=new Map();
 function count(secrets,left){
   if(left===0||secrets.length===1)return 1;
   const key=left+":"+secrets.join(",");
   if(cache.has(key))return cache.get(key);
   const best=Math.max(...codes.map(g=>[...Map.groupBy(secrets,s=>answer(s,g)).values()]
     .reduce((n,part)=>n+count(part,left-1),0)));
   cache.set(key,best);
   return best;
 }
 return count(codes,probes-Number(blank));
}
function presenceReply(secret,guess){
 // Fig. 4.2 of R-315 counts each guessed peg if that color occurs at all.
 // This is a contrast, not the standard multiplicity-sensitive rule.
 const black=Array.from(secret).filter((a,i)=>a===guess[i]).length;
 return black+":"+Array.from(guess).filter(c=>secret.includes(c)).length;
}
function fixedQueries(){
 return Math.max(...product(codes,codes).map(([f,g])=>
   new Set(codes.map(s=>originalReply(s,f)+"/"+originalReply(s,g))).size));
}
function run(image,blank,probes=2){
 const secondChoices=new Set();let correct=0;
 for(const secret of codes){
  let pc=image.start;
  for(const stage of plan(probes)){
   const row=image.rows[pc];
   if(!row?.port)return {status:"wrong-instruction"};
   const [mode,code]=row.port.split("/");
   if(mode!==stage||!codes.includes(code))return {status:"wrong-instruction"};
   const report=stage==="declare"?"ack":blank&&stage==="first"?"blank":originalReply(secret,code);
   if(stage==="second")secondChoices.add(code);
   if(stage==="declare")correct+=Number(code===secret);
   const step=advance(image,pc,JSON.stringify([report]));
   if(step.status!=="running")return {status:step.status};
   pc=step.pc;
  }
  if(image.rows[pc]?.done!==true)return {status:"not-finished"};
 }
 return {status:"finished",correct,secondChoices:secondChoices.size};
}
if(product(codes,codes).some(([s,g])=>tableReply(s,g)!==originalReply(s,g)))
 throw Error("world tables disagree with original rules");
const goodTwo=direct(2,false),blind=direct(2,true),fixed=fixedQueries(),goodThree=direct(3,false);
const byPresence=direct(2,false,presenceReply);
const two=inputs(false,27),full=inputs(false,27,3),blank=inputs(true,27);
const bestTwo=inputs(false,goodTwo),relaxed=inputs(true,blind);
const coherent=buildChecked(full),tooFew=buildChecked(two),refused=buildChecked(blank);
const coveredTwo=buildChecked(bestTwo),bestBlind=buildChecked(relaxed);
if(goodTwo!==26||fixed!==25||blind!==8||goodThree!==27||byPresence!==27||
   coherent.status!=="emitted"||coherent.claimed[0]!==String(goodThree)||
   tooFew.status!=="unrealizable-within-source"||refused.status!=="unrealizable-within-source"||
   coveredTwo.status!=="emitted"||coveredTwo.claimed[0]!==String(goodTwo)||
   bestBlind.status!=="emitted"||bestBlind.claimed[0]!==String(blind))
 throw Error("frozen compiler disagrees with the source and independent partition calculation");
const played=run(coherent.image,false,3),partial=run(coveredTwo.image,false),blurred=run(bestBlind.image,true);
if(played.status!=="finished"||played.correct!==goodThree||partial.status!=="finished"||partial.correct!==goodTwo||
   partial.secondChoices<2||blurred.status!=="finished"||blurred.correct!==blind)
 throw Error("emitted policy missed the original rule");
const edit=structuredClone(coherent.image);
delete edit.rows[edit.start].exits[Object.keys(edit.rows[edit.start].exits)[0]];
if(run(edit,false,3).status!=="outside-contract")throw Error("removed branch was not used");
console.log(JSON.stringify({played,partial,blurred,bestFixedTwo:fixed,
  twoProbesAtFullFloor:tooFew.status,blankFirstAtFullFloor:refused.status,twoProbesWithPresence:byPresence,
  missingBranch:"outside-contract"}));
if(process.argv.includes("--portable")){
 const {checkPortable}=await import("./check-portable.mjs");
 const result=await checkPortable(bestTwo,{
   score:26,replay:image=>run(image,false).correct,rejection:"invalid-image",
   driver:address=>{const [mode,code]=address.split("/");return [mode==="declare"?"ack":originalReply(codes[0],code)];},
   mutate:image=>{image.rows[image.start].port=ports.find(p=>p.address.startsWith("declare/")).address;}
 });
 if(result.liveCommands.map(x=>x.split("/")[0]).join()!=="first,second,declare")
   throw Error("portable runtime did not follow declared probe stages");
 console.log(JSON.stringify(result));
}
if(process.argv.includes("--validated")){
 const options={lean:process.env.LEAN??"lean"};
 for(const [job,blanked,probes,score] of [[full,false,3,27],[bestTwo,false,2,26],[relaxed,true,2,8]]){
   const image=buildValidated(job,options);
   if(image.status!=="validated"||image.value!==String(score)||run(image.image,blanked,probes).correct!==score)
     throw Error("the unchanged validator did not agree: "+JSON.stringify({status:image.status,reason:image.reason}));
 }
 for(const [job,image,expected] of [[two,coveredTwo.image,"threshold"],[blank,bestBlind.image,"threshold"],[full,edit,"badBranch"]]){
   const result=validateEmitted(job,image,options);
   if(result.status!=="validator-rejected"||!result.reason.includes(expected))
     throw Error("unexpected validation of altered claim: "+JSON.stringify(result));
 }
 console.log(JSON.stringify({validatedThree:27,validatedBestTwo:26,validatedBlankFirst:8}));
}

if(process.argv.includes("--deterministic-law")){
 const {elaborateWorldTables}=await import("./world-tables.mjs");
 const expressed=structuredClone(worldDescription);
 const s=["read","secret"],g=["parameter","guess"], at=(x,i)=>["at",x,i];
 const count=(x,c)=>["add",...[0,1,2].map(i=>["indicator",["eq",at(x,i),c]])];
 const black=["add",...[0,1,2].map(i=>["indicator",["eq",at(s,i),at(g,i)]])];
 const total=["add",...colors.map(c=>["min",count(s,c),count(g,c)])];
 expressed.deterministicLaws={scoreGuess:{read:{secret:"code"},parameters:{guess:"code"},
   write:{correct:"flag"},report:["concat",["intText",black],":",["intText",["sub",total,black]]],
   patch:{correct:{value:["eq",s,g]}}}};
 for(const [guess,old] of Object.entries(expressed.modules.game))
   expressed.modules.game[guess]={read:old.read,write:old.write,law:{name:"scoreGuess",arguments:{guess}}};
 const loadable=JSON.parse(JSON.stringify(expressed));
 const world=elaborateWorldTables(loadable);
 if(world.status!=="checked")throw Error("term world did not elaborate: "+JSON.stringify(world));
 for(const [secret,guess] of product(codes,codes)){
   const result=world.world.ops["first:"+guess]({x:{secret,correct:false},g:0,w:1n});
   if(result.length!==1||result[0][0]!==originalReply(secret,guess)||result[0][1].x.correct!==(secret===guess)||result[0][1].w!==1n)
     throw Error("law disagrees with original independent scoring");
 }
 const authored={...bestTwo,worldDescription:loadable}, emitted=buildChecked(authored);
 if(emitted.status!=="emitted"||emitted.claimed[0]!=="26"||run(emitted.image,false).correct!==26||
    JSON.stringify(emitted.image)!==JSON.stringify(coveredTwo.image)||
    validateEmitted(authored,emitted.image).status!=="outside-validator-profile")
   throw Error("term elaboration did not drive the existing checked source path");
 console.log(JSON.stringify({deterministicWorld:{lawBodies:1,instances:codes.length,independentReplies:codes.length**2,twoProbes:26}}));
}
