import {assemble} from "./world.mjs";

import {advance, act, sq} from "./core.mjs";
const HOLD=Object.freeze({flaw:true,blemish:true,painted:false,processed:false,notified:false});
const GOOD=Object.freeze({...HOLD,flaw:false,blemish:false});
const done=x=>x.painted&&x.processed&&x.notified;
const codes={paint:"p",inspect:"i",ship:"s",reject:"r",notify:"n"};
const commands=Object.entries(codes).map(([op,address])=>({op,address,kind:"command"}));
const op=(read,write,scale,run)=>({read,write,scale,run});
const row=(mass,patch={},label="ack")=>({mass,patch,label});
const manufactureModules={
 robot:{
   paint:op(["processed"],["painted","blemish"],20n,s=>s.processed?[row(20n)]:[row(19n,{painted:true,blemish:false}),row(1n)]),
   ship:op(["flaw","processed"],["processed"],1n,s=>[row(1n,!s.flaw&&!s.processed?{processed:true}:{})]),
   reject:op(["flaw","processed"],["processed"],1n,s=>[row(1n,s.flaw&&!s.processed?{processed:true}:{})])
 },
 inspection:{read:op(["indexed"],[],10n,s=>s.indexed?[row(9n,{},"bad"),row(1n,{},"ok")]:[row(10n,{},"ok")])},
 dispatch:{notify:op(["priorProcessing"],["notification"],1n,s=>[row(1n,s.priorProcessing?{notification:true}:{})])}
};
const manufactureBindings={robot:Object.fromEntries(["flaw","blemish","painted","processed"].map(k=>[k,k])),inspection:{indexed:"blemish"},dispatch:{priorProcessing:"processed",notification:"notified"}};
const manufactureSync={inspect:{with:[["inspection","read"]],report:"inspection"},
 ...Object.fromEntries(["paint","ship","reject"].map(k=>[k,{with:[["robot",k]],report:null}])),
 notify:{with:[["dispatch","notify"]],report:null}};
function request(first,second,threshold,wiring=manufactureBindings){
 const material=assemble({modules:manufactureModules,bind:wiring,sync:manufactureSync,semantics:"weighted"});
 if(material.status!=="checked")return material;
 return {world:material.world,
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

export {codes,request,enumerate,manufactureBindings};
