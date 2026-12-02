import {compileController, act, budget} from './core.mjs';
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
