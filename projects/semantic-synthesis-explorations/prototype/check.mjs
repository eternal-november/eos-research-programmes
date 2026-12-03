import {compileController, act, budget} from './core.mjs';
import {buildChecked,checkInstalled} from './verify-installed.mjs';
import {battery} from './battery.mjs';
import {inspection} from './inspection.mjs';
const out={battery:[0,.9,1.9].map(battery),inspection:[inspection(0),inspection(1),inspection(1,true)]};
if(out.inspection.map(x=>x.feasible).join(",")!=="true,false,true"||out.inspection[2].p.some(x=>x[0]!=="probe"))throw Error("qualified timing");
const wrong=Object.fromEntries(Object.entries({subject:{subject:"B"},supplier:{supplier:"other"},version:{version:1},delay:{arrival:1}}).map(([key,val])=>[key,inspection(0,false,val)]));
if(Object.values(wrong).some(x=>x.feasible))throw Error("unqualified report lowered to a lucky world");
const holes=[inspection(0,false,{},"ambiguous"),inspection(0,false,{},"inconsistent")];
if(holes[0].status!=="ambiguous"||holes[1].status!=="inconsistent")throw Error("binding errors");
console.log(JSON.stringify({...out,wrong,holes}));

const term={x:1,g:0,w:5n};
const base={world:{ops:{step:z=>[["ok",z]]}},source:act("step"),initial:[term],doctrine:{floors:[0n],done:()=>true,score:()=>0n},target:{ports:[{op:"step",kind:"command",address:"targetStep"}]},semantics:"weighted",interpretation:"exact"};
if(compileController(base).status!=="emitted"||compileController({...base,target:{ports:[]}}).status!=="unresolved")throw Error("command binding gate");
for (const operation of [z=>[["lost",{...z,w:4n}]],z=>[["mint",{...z,w:6n}]],z=>[["false-empty",{...z,w:0n}]],z=>[]]){
 let reject=false;
 try{compileController({...base,world:{ops:{step:operation}}});}catch(e){reject=/mass|outcomes/.test(String(e));}
 if(!reject)throw Error("invalid primitive accepted");
}
console.log("target binding and transition evidence guards pass");

const witness={g:0,w:1n,x:{ok:true}};
const premises={initial:"same-input",mission:"same-objective","world:step":"same-support","target:step":"same-delivery"};
const supportRequest=(copies,score,floor)=>({
 world:{ops:{step:z=>Array.from({length:copies},()=>["ok",z])}},source:act("step"),initial:[witness],
 doctrine:{done:x=>x.ok,score:()=>score,floors:[floor]},semantics:"support",interpretation:"exact",premises,
 target:{ports:[{op:"step",kind:"command",address:"targetStep"}],delivered:{step:[{raw:"ok",report:"ok",delay:0}]}}
});
for(const copies of [1,2]){
 const outcome=supportRequest(copies,1n,2n);
 const baseline=supportRequest(copies,0n,0n), code=buildChecked(baseline);
 if(compileController(outcome).status!=="unresolved"||buildChecked(outcome).status!=="unresolved"||
    checkInstalled(outcome,code).status!=="unresolved")throw Error("support inferred quantitative mass from duplicating a row");
 if(code.status!=="emitted"||checkInstalled(baseline,code).status!=="verified-relative-to-premises")
  throw Error("support safety depends on how often a transition was listed");
 if(buildChecked(supportRequest(copies,1n,0n)).status!=="unresolved")throw Error("unqualified numeric callback was silently ignored");
}
const weighted=(copies)=>({...supportRequest(copies,1n,2n),semantics:"weighted",initial:[{...witness,w:2n}],
 world:{ops:{step:z=>Array.from({length:copies},()=>["ok",{...z,w:z.w/BigInt(copies)}])}}});
for(const copies of [1,2]){
 const job=weighted(copies), result=buildChecked(job);
 if(result.status!=="emitted"||result.claimed[0]!=="2"||checkInstalled(job,result).status!=="verified-relative-to-premises")
  throw Error("mass-preserving split changed the weighted score");
}
