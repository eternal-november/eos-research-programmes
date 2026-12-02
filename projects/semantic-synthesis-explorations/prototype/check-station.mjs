
import {spawnSync} from "node:child_process";
import {assemble} from "./world.mjs";
import {budget} from "./core.mjs";
import {buildChecked,checkInstalled} from "./verify-installed.mjs";
const run=x=>{
 const y=spawnSync("python",["station-driver.py"],{input:JSON.stringify(x),encoding:"utf8"});
 if(y.status!==0)throw Error(y.stderr||String(y.error));
 return JSON.parse(y.stdout);
};
const table=run({task:"measure"}), portNames=["tag","east","north","read"];
const rev="2b1b6136a242c164e53081b794ebf10d904cbaae";
const row=(patch,label)=>({patch,label});
const close=(pose,station)=>{
 if(!pose)return false;
 const y=pose[2]-(station==="east"?0:Math.PI/2);
 return Math.hypot(pose[0]-.22,pose[1])<=.04&&Math.abs(Math.atan2(Math.sin(y),Math.cos(y)))<=.09;
};
function stationSource(kind,stations){
 const op=(read,write,run)=>({read,write,run});
 const connector={
  tag:op(["mount"],[],s=>[row({},s.mount)]),
  read:op(["mount","pose","moved"],["got"],s=>s.moved?[row({got:close(s.pose,s.mount)},close(s.pose,s.mount)?"sample":"no-contact")]:null)
 };
 const body=Object.fromEntries(["east","north"].map(ask=>[ask,op(["start","moved"],["pose","moved"],s=>{
  if(s.moved)return null;
  const datum=table.find(d=>d.kind===kind&&d.ask===ask&&d.start===s.start);
  if(!datum)throw Error("unqualified driver measurement");
  return [row({moved:true,pose:datum.pose},"ack")];
 })]));
 const sem=assemble({modules:{body,connector},bind:{body:{start:"start",pose:"pose",moved:"moved"},connector:{mount:"mount",pose:"pose",moved:"moved",got:"got"}},
  semantics:"support",sync:Object.fromEntries(portNames.map(k=>{
    const id=Object.hasOwn(body,k)?"body":"connector";return [k,{with:[[id,k]],report:id}];
  }))});
 if(sem.status!=="checked")throw Error("model wiring");
 const codes={tag:["east","north"],east:["ack"],north:["ack"],read:["sample","no-contact"]};
 const target={ports:portNames.map(op=>({op,address:(Object.hasOwn(body,op)?"robot:":"panel:")+op,kind:"command"})),
  delivered:Object.fromEntries(portNames.map(op=>[op,codes[op].map(raw=>({raw,report:raw,delay:0}))]))};
 const named=["initial","mission",...portNames.flatMap(k=>["world:"+k,"target:"+k])];
 return {world:sem.world,source:budget(3,portNames),target,semantics:"support",interpretation:"exact",
  premises:Object.fromEntries(named.map(k=>[k,[rev,kind,stations.join("+"),k].join("/")])),
  initial:stations.flatMap(mount=>[0,1,2].map(start=>({g:0,w:1n,x:{start,mount,moved:false,pose:null,got:false}}))),
  doctrine:{done:x=>x.got,score:()=>0n,floors:[0n]}};
}
const results=[];
for(const [kind,stations] of [["position",["east"]],["position",["north"]],["pose",["north"]],["pose",["east","north"]],["position",["east","north"]]]){
 const config=stationSource(kind,stations), built=buildChecked(config);
 const expected=kind==="pose"||stations.join()==="east";
 if((built.status==="emitted")!==expected)throw Error("backend-station capability mismatch");
 if(!expected){results.push({kind,stations,status:built.status});continue;}
 if(checkInstalled(config,built).status!=="verified-relative-to-premises")throw Error("installed image");
 const cases=run({task:"replay",kind,stations,image:built.image});
 if(cases.some(c=>!c.handled||!c.sample))throw Error("failed source-level station run");
 results.push({kind,stations,success:cases.length,paths:[...new Set(cases.map(c=>c.trace.map(a=>a.join(":")).join(" "))) ]});
}
console.log(JSON.stringify(results));
