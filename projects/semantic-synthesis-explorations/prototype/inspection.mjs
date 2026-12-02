import {elaborateBindings, prepareTarget, advance,sq,act,budget,compileController} from './core.mjs';
const H=5,D=8,scale=400n*3n**BigInt(D), cs=[30n,45n],ds=[2,3], cp=7n;
const sources=[[[0n,1n],[2n,3n]],[[1n,3n],[3n,1n]]];
const qualified=(p,expected,clock)=>{
 if(!p || p.arrival>clock) return undefined;
 if(["subject","supplier","version","kind"].some(f=>p[f]!==expected[f]))return undefined;
 return p.value;
};
function inspection(ready,lower=false,mut={},alter=null){
 const records=[{subject:"A",supplier:"lab",version:2,kind:"mean"},{subject:"B",supplier:"lab",version:2,kind:"mean"},{subject:"A",supplier:"lab",version:1,kind:"mean"}];
 
 const bindings=elaborateBindings({domains:{report:[0,1,2],wire:alter==="ambiguous"?[0,1]:alter==="inconsistent"?[]:[0]},
  equalities:[["report","wire"]],requirements:{report:{sort:"qualified observation",kind:"mean"}}});
 if(bindings.status!=="checked")return {status:bindings.status,holes:bindings.holes};
 const expect=records[bindings.lookup.report];
 const packet=g=>({...expect,value:g,arrival:ready,...mut});

 const ms=[[[0n,4n]],[[2n,4n]],sources[1]];
 const nbase=100n*3n**8n,baseW=3n**5n;
 const zero={t:0,k:0,power:0,spent:0n};
 const init=ms.flatMap((xs,g)=>xs.map(([theta,w])=>({x:{...zero,theta,g},g,w:w*baseW})));
 function step(z,a){
  const x=z.x, newT=x.t+({probe:1,ref:2,fast:1,report:0}[a]);
  const qualifiedBefore=qualified(packet(z.g),expect,x.t), qualifiedAfter=qualified(packet(z.g),expect,newT);
  if(a==="report")return [[qualifiedBefore===undefined?"u":"r"+qualifiedBefore,z]];
  if(x.k===2||newT>5)return null;
  const k=x.k+(a==="probe"?0:1);
  if(newT+2-k>5)return null;
  const suffix=qualifiedBefore===undefined&&qualifiedAfter!==undefined?"-r"+qualifiedAfter:"";
  const y={...x,t:newT,k,spent:x.spent+(a==="probe"?7n:a==="ref"?cs[x.k]:0n),
     power:x.power+(a==="fast"?ds[x.k]:0)};
  if(a!=="probe")return [["n"+suffix,{...z,x:y}]];
  return [[ "y"+suffix,{...z,x:y,w:z.w/3n*x.theta} ],
          [ "f"+suffix,{...z,x:y,w:z.w/3n*(3n-x.theta)} ]];
 }
 const names=["ref","fast","probe"];
 const W={ops:Object.fromEntries(["report",...names].map(a=>[a,z=>step(z,a)]))};
 const thresholds=lower?[18n,18n,28n]:[25n,25n,28n];
 const doc={done:x=>x.k===2,score:x=>(nbase/3n**BigInt(x.power)*x.theta**BigInt(x.power))-(nbase/100n*x.spent),
 floors:thresholds.map(k=>k*4n*baseW*nbase/100n)};
 

 const target={ports:[{op:"report",kind:"command",address:"mbox/receive"},{op:"probe",kind:"command",address:"plant/read"},{op:"fast",kind:"command",address:"plant/quick"},{op:"ref",kind:"command",address:"plant/reference"}]};
 
 const source=sq(act("report"),budget(5,names));
 const result=compileController({world:W,source,initial:init,doctrine:doc,target,semantics:"weighted",interpretation:"exact"});
 if(result.status!=="emitted")return {ready,lower,plans:result.candidates,feasible:false,status:result.status};
 const program=result.program;
 const missing=prepareTarget({...target,ports:target.ports.filter(x=>x.op!=="probe")},["report",...names]);
 if(missing.status!=="unresolved")throw Error("missing target port passed");
 // Independent fixture: device owns scenario, atom, private physical state and actual packet.
 // Controller step receives only its program counter and the event code.
 const nativeAddresses=new Map([["mbox/receive","report"],["plant/read","probe"],["plant/quick","fast"],["plant/reference","ref"]]);
 const nativeTime={report:0,probe:1,fast:1,ref:2};
 const sourceScore=(x,theta)=>x.fastFactors.reduce((v,k)=>(v*theta**BigInt(k))/3n**BigInt(k),scale)-x.cost*scale/100n;
 function decodeRaw(raw,session){
  let tag=raw.sample===true?"y":raw.sample===false?"f":"n";
  const packet=raw.packets[0];
  const proper=packet&&packet.subject==="A"&&packet.supplier==="lab"&&packet.version===2&&packet.kind==="mean"&&packet.arrival<=raw.clock;
  const atom=proper&&!session.seen?"r"+packet.value:null;
  if(raw.kind==="poll")return {label:atom??"u",seen:!!atom||session.seen};
  return {label:atom?tag+"-"+atom:tag,seen:!!atom||session.seen};
 }
 let runs=0,rejectedCorruption=0,rejectedBranchMutation=0;
 const p=ms.map((atoms,g)=>{
  let first=undefined;
  function stepNative(pc,phys,session,theta,weight,pkt,image=program){
   const i=image.rows[pc];
   if(i.done){
     if(phys.count!==2||phys.clock>5)throw Error("native deadline");
     runs++; return {value:weight*sourceScore(phys,theta),status:"complete"};
   }
   const a=nativeAddresses.get(i.port);if(!a)throw Error("invalid native target");
   if(a!=="report"&&first===undefined)first=a;
   const time=phys.clock+nativeTime[a], k=phys.count, route=a==="fast"||a==="ref";
   if(time>5||route&&k>=2)throw Error("native legality");
   const Y={clock:time,count:k+Number(route),fastFactors:a==="fast"?[...phys.fastFactors,ds[k]]:phys.fastFactors,cost:phys.cost+(a==="ref"?cs[k]:a==="probe"?cp:0n)};
   let sum=0n;
   for(const [possibly,mult] of a==="probe"?[[true,theta],[false,3n-theta]]:[[null,3n]]){
    if(mult===0n)continue;
    const raw={kind:a==="report"?"poll":"plant",sample:possibly,clock:time,packets:pkt.arrival<=time?[pkt]:[]};
    const evt=decodeRaw(raw,session), turn=advance(image,pc,evt.label);
    if(turn.status!=="running")return {status:"outside-contract",port:i.port,label:evt.label};
    const next=stepNative(turn.pc,Y,evt,theta,weight*mult/3n,pkt,image);
    if(next.status!=="complete")return next;sum+=next.value;
   }
   return {status:"complete",value:sum};
  }
  let rawValue=0n;
  for(const atom of atoms){
    const [theta,w]=atom, phys={clock:0,count:0,fastFactors:[],cost:0n};
    const pass=stepNative(program.start,phys,{seen:false},theta,w*baseW,packet(g));
    if(pass.status!=="complete")throw Error("native run rejected actual declared event");
    rawValue+=pass.value;
    if(ready===0){
      const negative=stepNative(program.start,phys,{seen:false},theta,w*baseW,{...packet(g),supplier:"lookalike"});
      if(negative.status!=="outside-contract"||negative.port!=="mbox/receive")throw Error("missing reject without valid port evidence");
      rejectedCorruption++;
      const rows=program.rows.slice(), exits={...rows[program.start].exits};delete exits["r"+g];
      rows[program.start]={...rows[program.start],exits};
      const bad=stepNative(program.start,phys,{seen:false},theta,w*baseW,packet(g),{...program,rows});
      if(bad.status!=="outside-contract")throw Error("runtime ignored generated branch removal");
      rejectedBranchMutation++;
    }
  }
  const score=rawValue/(4n*baseW);
  if(score*baseW!==result.plan.value[g]||score<thresholds[g]*scale/100n)throw Error("independent native source mismatch");
  return [first,String(score)];
 });
 return {ready,lower,plans:result.candidates,feasible:true,p,runs,rejectedCorruption,rejectedBranchMutation};
}

export {inspection};
