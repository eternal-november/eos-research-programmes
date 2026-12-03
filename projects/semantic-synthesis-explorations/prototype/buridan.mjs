import {readFileSync} from "node:fs";
import {elaborateWorldTables} from "./world-tables.mjs";

import {advance, act, sq} from "./core.mjs";
const HOLD=Object.freeze({flaw:true,blemish:true,painted:false,processed:false,notified:false});
const GOOD=Object.freeze({...HOLD,flaw:false,blemish:false});
const done=x=>x.painted&&x.processed&&x.notified;
const codes={paint:"p",inspect:"i",ship:"s",reject:"r",notify:"n"};
const commands=Object.entries(codes).map(([op,address])=>({op,address,kind:"command"}));
const manufactureWorld=JSON.parse(readFileSync(new URL("./manufacture-world.json",import.meta.url),"utf8"));
const manufactureBindings=manufactureWorld.bind;
function request(first,second,threshold,wiring=manufactureBindings,worldDescription=manufactureWorld){
 const material=elaborateWorldTables({...worldDescription,bind:wiring});
 if(material.status!=="checked")return material;
 return {world:material.world,
 source:sq(act(first),act(second),{op:"choose",names:["ship","reject"]},act("notify")),
 initial:[{g:0,x:HOLD,w:600n},{g:0,x:GOOD,w:1400n}],
 doctrine:{floors:[threshold],done:()=>true,score:x=>done(x)?1n:0n},
 semantics:"weighted", interpretation:"exact", target:{ports:commands}};
}
// Independent check: 2,000 equiprobable samples from the source.
// This decoder/plant has no access to exactRows, the compiler's states or generated reasoning.
function enumerate(emitted=null, authored=null, flip=null, onPaint=null,initialBlemish=flaw=>flaw){
 let successes=0, traces=new Map();
 for(let initial=0;initial<10;initial++)for(let p=0;p<20;p++)for(let i=0;i<10;i++){
  const flaw=initial<3;
  let blemish=initialBlemish(flaw), paint=false, processed=false, notified=false, seen=null, pc=emitted?.start;
  let actions=[], events=[], disposition=0;
  for(let step=0;step<4;step++){
   const op=emitted?emitted.rows[pc]?.port:step<2?authored.order[step]:step===2?authored.rule[seen]:"n";
   if(!op)throw Error("executable incomplete");
   let event="ack";
   switch(op){
    case "i": seen=(blemish&&i<9)?"bad":"ok"; event=seen;break;
    case "p": {
     const before=blemish;
     if(!processed&&p<19){paint=true;blemish=false;}
     onPaint?.({flaw,before,after:blemish});
     break;
    }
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

export {codes,request,enumerate,manufactureBindings,manufactureWorld};
