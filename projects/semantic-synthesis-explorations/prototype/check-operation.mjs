
import {mkdtempSync,writeFileSync,readFileSync,readdirSync,rmSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {openSQLite} from "./sqlite-driver.mjs";
import {sq,act,advance,compileController} from "./core.mjs";
import {buildChecked} from "./verify-installed.mjs";
import {reservationWorld} from "./reservation-world.mjs";
import {exportInvocation} from "./operation.mjs";
const original=reservationWorld(), built=buildChecked(original), expansion=exportInvocation(original,built);
if(expansion.status!=="exported")throw Error("could not export");
const choices=["send","priority"];
const sourceClient=sq(act("fulfil"),{op:"choose",names:choices});
const usable=x=>x.used===1&&x.mark===1&&!x.open&&!x.bad;
const finish=(name,z)=>usable(z.x)?[["ok",{...z,x:{...z.x,completed:true,mode:name,dispatchDone:z.elapsed+(name==="send"?3:1)}}]]:null;
function requestClient(collapse){
 return {world:{ops:{fulfil:z=>{
  const rows=expansion.invoke(z);return collapse&&rows?rows.map(([,q])=>["done",q]):rows;
 },send:z=>finish("send",z),priority:z=>finish("priority",z)}},
 source:sourceClient,initial:original.initial,semantics:"support",interpretation:"exact",
 target:{ports:["fulfil",...choices].map(op=>({op,kind:"command",address:op}))},
 doctrine:{floors:[0n],score:()=>0n,done:x=>usable(x)&&x.completed&&x.dispatchDone<=10&&(x.mode!=="priority"||x.dispatchDone>8)}};
}
const good=compileController(requestClient(false)), bad=compileController(requestClient(true));
if(good.status!=="emitted"||bad.status!=="unrealizable-within-source")throw Error("wrong consumer exposure");
const actions=Object.fromEntries(Object.entries(good.program.rows[good.program.start].exits).map(([k,v])=>[k,good.program.rows[v].port]));
if(actions["done:4"]!=="send"||actions["done:5"]!=="send"||actions["done:9"]!=="priority")throw Error("lost caller obligation");
const initial=original.initial[0];
if(expansion.invoke({...initial,x:{...initial.x,used:1}})!==null)throw Error("outside qualified initial state");
const summary={actions,withoutReturnEvidence:bad.status};
built.image.rows[built.image.start].done=true;
if(expansion.program().rows[expansion.program().start].done)throw Error("unsealed caller-owned image");
function play(image,perform){
 let pc=image.start, count=0;
 while(!image.rows[pc]?.done){
  const row=image.rows[pc];
  if(!row||count>=image.rows.length)throw Error("malformed installed program");
  const v=advance(image,pc,perform(row.port));count++;
  if(v.status!=="running")throw Error("unexpected installed event");
  pc=v.pc;
 }
 return count;
}
const runDirectory=mkdtempSync(join(tmpdir(),"semantic-operation-"));
try{
 const cases=[];
 for(const fault of ["none","before","after"]){
  const device=openSQLite(join(runDirectory,fault+".db"),{disconnect:fault});
  let count=0,mode=null;
  let outward=0;
  try{
   outward=play(good.program,port=>{
    if(port==="fulfil"){
      if(count!==0)throw Error("inner call repeated");
      count=play(expansion.program(),inner=>{
       const report=device.perform(inner);
       const watch=device.durable();if(watch.used!==watch.mark||watch.used>1)throw Error("non-atomic intermediate effect");
       return JSON.stringify([report]);
      });
      return "done:"+count;
    }
    if(port!=="priority"&&port!=="send"||mode!==null)throw Error("invalid dispatch");
    const durable=device.durable();
    if(durable.used!==1||durable.mark!==1||device.open())throw Error("caller dispatched an uncommitted order");
    mode=port;
    writeFileSync(join(runDirectory,fault+"."+mode+".queue"),JSON.stringify({order:"R",quantity:durable.used}),{flag:"wx"});
    return "ok";
   });
   const path=join(runDirectory,fault+"."+mode+".queue");
   const found=JSON.parse(readFileSync(path,"utf8"));
   const elapsed=count+(mode==="send"?3:1), matching=readdirSync(runDirectory).filter(n=>n.startsWith(fault+".")&&n.endsWith(".queue"));
   if(outward!==2||matching.length!==1||found.order!=="R"||found.quantity!==1||
      elapsed>10||(mode==="priority"&&count+3<=10))throw Error("native caller violated source");
   cases.push({fault,count,mode,elapsed});
  }finally{device.close();}
 }
 if(cases.map(c=>[c.count,c.mode,c.elapsed].join("/")).join()!=="4/send/7,9/priority/10,5/send/8")throw Error("native route mismatch");
 console.log(JSON.stringify({...summary,native:cases}));
}finally{rmSync(runDirectory,{recursive:true,force:true});}
