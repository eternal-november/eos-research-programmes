
import {compileController, advance, act, sq} from "./core.mjs";
const HOLD=Object.freeze({flaw:true,blemish:true,painted:false,processed:false,notified:false});
const GOOD=Object.freeze({...HOLD,flaw:false,blemish:false});
const done=x=>x.painted&&x.processed&&x.notified;
const codes={paint:"p",inspect:"i",ship:"s",reject:"r",notify:"n"};
const commands=Object.entries(codes).map(([op,address])=>({op,address,kind:"command"}));
const exactRows=(z,action)=>{
 const {x,w}=z;
 function row(label, weight, changes={}){
  return [label,{...z,x:{...x,...changes},w:weight}];
 }
 if(action==="inspect")return x.blemish?[row("bad",w*9n/10n),row("ok",w/10n)]:[row("ok",w)];
 if(action==="paint")return x.processed?[row("ack",w)]:[row("ack",w*19n/20n,{painted:true,blemish:false}),row("ack",w/20n)];
 if(action==="ship")return [row("ack",w,!x.processed&&!x.flaw?{processed:true}:{})];
 if(action==="reject")return [row("ack",w,!x.processed&&x.flaw?{processed:true}:{})];
 if(action==="notify")return [row("ack",w,x.processed?{notified:true}:{})];
 throw Error("unknown primitive");
};
function request(first,second,threshold){
 return {world:{ops:Object.fromEntries(Object.keys(codes).map(a=>[a,z=>exactRows(z,a)]))},
 source:sq(act(first),act(second),{op:"choose",names:["ship","reject"]},act("notify")),
 initial:[{g:0,x:HOLD,w:600n},{g:0,x:GOOD,w:1400n}],
 doctrine:{floors:[threshold],done:()=>true,score:x=>done(x)?1n:0n},
 semantics:"weighted", interpretation:"exact", target:{ports:commands}};
}
// Independent check: 2,000 equiprobable samples from the source.
// This decoder/plant has no access to exactRows, the compiler's states or generated reasoning.
function enumerate(emitted=null, authored=null, flip=null){
 let successes=0, traces=new Map();
 for(let initial=0;initial<10;initial++)for(let p=0;p<20;p++)for(let i=0;i<10;i++){
  const flaw=initial<3;
  let blemish=flaw, paint=false, processed=false, notified=false, seen=null, pc=emitted?.start;
  let actions=[], events=[], disposition=0;
  for(let step=0;step<4;step++){
   const op=emitted?emitted.rows[pc]?.port:step<2?authored.order[step]:step===2?authored.rule[seen]:"n";
   if(!op)throw Error("executable incomplete");
   let event="ack";
   switch(op){
    case "i": seen=(blemish&&i<9)?"bad":"ok"; event=seen;break;
    case "p": if(!processed&&p<19){paint=true;blemish=false;}break;
    case "s": disposition++; if(!flaw)processed=true;break;
    case "r": disposition++; if(flaw)processed=true;break;
    case "n": notified=processed;break;
    default:throw Error("not a physical target port");
   }
   actions.push(op);events.push(event);
   if(emitted){
     const turn=advance(emitted,pc,flip?.(step,event)??event);
     if(turn.status!=="running")return {status:turn.status};
     pc=turn.pc;
   }
  }
  if((emitted&&!emitted.rows[pc].done)||disposition!==1)throw Error("not the source envelope");
  const passed=paint&&processed&&notified;
  if(passed)successes++;
  const key=actions.join("")+":"+events.join(",")+":"+String(passed);
  traces.set(key,(traces.get(key)??0)+1);
 }
 return {successes,traces:Object.fromEntries(traces)};
}
const ip=request("inspect","paint",1601n),pi=request("paint","inspect",1601n);
const x=compileController(ip), y=compileController(pi),bestSwapped=compileController({...pi,doctrine:{...pi.doctrine,floors:[0n]}});
if(x.status!=="emitted"||y.status!=="unrealizable-within-source"||bestSwapped.status!=="emitted")throw Error("wrong source assessment");
const first=enumerate(x.program),second=enumerate(bestSwapped.program);
const strategies=order=>Object.fromEntries(["s","r"].flatMap(bad=>["s","r"].map(ok=>[bad+ok,enumerate(null,{order,rule:{bad,ok}}).successes])));
const direct={inspectFirst:strategies(["i","p"]),paintFirst:strategies(["p","i"])};
if(x.plan.value[0]!==BigInt(first.successes)||Math.max(...Object.values(direct.inspectFirst))!==first.successes||first.successes!==1843)throw Error("published repro");
if(bestSwapped.plan.value[0]!==BigInt(second.successes)||Math.max(...Object.values(direct.paintFirst))!==second.successes||second.successes!==1330)throw Error("swapped repro");
const badRow=x.program.rows.slice(), original=badRow[x.program.start];
const exits={...original.exits}; delete exits.bad;
badRow[x.program.start]={...original,exits};
if(enumerate({...x.program,rows:badRow}).status!=="outside-contract")throw Error("generated branch bypassed");
const simple=direct.inspectFirst.ss;
if(simple>=1601||first.successes<=simple)throw Error("trivial baseline");
console.log(JSON.stringify({publishedAuthoredOrder:first,matchedPaintFirst:second,publishedThresholdReordered:y.status,matchedEnumeration:direct,removedBranch:"rejected"}));
