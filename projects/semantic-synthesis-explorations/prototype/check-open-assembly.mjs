import assert from 'node:assert/strict';
import {checkOpenAssembly,installOpenAssembly} from './open-assembly.mjs';
import {mkdtempSync,writeFileSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join,resolve} from 'node:path';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';

const clone=structuredClone;
const eq=(name,n)=>['eq',['field',name,'int'],n];
const bit=name=>['field',name,'bool'];
const node=(command,after,on={},final=false)=>({command,after,on,final});
function permutations(xs){return xs.length?xs.flatMap((v,i)=>permutations(xs.filter((_,j)=>j!==i)).map(p=>[v,...p])):[[]];}
// Algebraic finite register operations, without a domain narrative. All
// initial values and all interleavings of two fixed local transducers.
function family(p,{delivery='now'}={}){
 const n=p.length,D=Array.from({length:n},(_,i)=>i),modules={M:{}};
 modules.M.read={read:{v:'D'},write:{},cases:D.map(v=>({when:{v},outcomes:[{label:'seen:'+v,patch:{}}]}))};
 modules.M.permute={read:{v:'D'},write:{v:'D'},cases:D.map(v=>({when:{v},outcomes:[{label:'changed:'+p[v],patch:{v:p[v]}}]}))};
 for(const k of D)modules.M['use:'+k]={read:{v:'D'},write:{valid:'B',done:'B'},cases:D.map(v=>({when:{v},outcomes:[{label:'settled',patch:{valid:v===k,done:true}}]}))};
 const ops=Object.keys(modules.M),worldDescription={semantics:'support',sorts:{D,B:[false,true]},
   cells:{v:'D',valid:'B',done:'B'},modules,bind:{M:{v:'v',valid:'valid',done:'done'}},
   sync:Object.fromEntries(ops.map(op=>[op,{with:[['M',op]],report:'M'}]))};
 const changed=Object.fromEntries(D.map(k=>['changed:'+k,2+k]));
 const wait=2+n,final=3+n;
 const actors={A:{start:0,rows:[node('read',1,Object.fromEntries(D.map(k=>['changed:'+k,0]))),
   node(null,null,{...Object.fromEntries(D.map(k=>['seen:'+k,2+k])),...Object.fromEntries(D.map(k=>['changed:'+k,1]))}),
   ...D.map(k=>node('use:'+k,wait,changed)),
   node(null,null,{...Object.fromEntries(D.map(k=>['changed:'+k,wait])),settled:final}),node(null,null,Object.fromEntries(D.map(k=>['changed:'+k,final])),true)]},
   B:{start:0,rows:[node('permute',1),node(null,null,{},true)]}};
 const target={actors:[{id:'A',ports:Object.fromEntries(ops.filter(op=>op!=='permute').map(op=>[op,'p:'+op]))},
   {id:'B',ports:{permute:'p:permute'}}],protocol:{start:0,rows:[{grants:{A:0,B:0},events:[]}]},
   delivery:Object.fromEntries(ops.map(op=>[op,op==='read'?D.map(k=>({raw:'seen:'+k,alternatives:[[{actor:'A',report:'seen:'+k,delay:0}]]})):
     op==='permute'?D.map(k=>({raw:'changed:'+k,alternatives:[delivery==='mute'?[]:[{actor:'A',report:'changed:'+k,delay:delivery==='late'?1:0}]]})):
       [{raw:'settled',alternatives:[[{actor:'A',report:'settled',delay:0}]]}]]))};
 const job={kind:'open-controller-assembly',worldDescription,target,
   initial:D.map(v=>({x:{v,valid:true,done:false},delivered:[[],[]]})),
   specification:{invariant:bit('valid'),accept:bit('done'),completion:'sure'}};
 return {job,image:{kind:'local-controller-assembly/v1',actors}};
}
function alone(job,image,id){
 const j=clone(job),a=job.target.actors.find(a=>a.id===id);j.target.actors=[clone(a)];
 j.target.protocol={start:0,rows:[{grants:{[id]:0},events:[]}]};
 j.initial=j.initial.map(x=>({...x,delivered:[[]]}));
 for(const rs of Object.values(j.target.delivery))for(const r of rs)r.alternatives=r.alternatives.map(xs=>xs.filter(x=>x.actor===id));
 // Declaration still contains unused operations; no actor gains their ports.
 if(id==='B')j.specification.accept=true;
 return {job:j,image:{kind:image.kind,actors:{[id]:clone(image.actors[id])}}};
}
// Structural completion-observability mutation: a shared native step can
// leave an uncontrollable step enabled or disabled behind the same report.
function hiddenQuiescence(reveal){
 const {job,image}=family([1,0]),w=job.worldDescription;
 w.modules.M.choose={read:{},write:{v:'D'},cases:[{when:{},outcomes:[
   {label:'quiet',patch:{v:0}},{label:'live',patch:{v:1}}]}]};
 w.modules.M.drain={read:{v:'D'},write:{v:'D'},cases:[
   {when:{v:0},disabled:true},{when:{v:1},outcomes:[{label:'done',patch:{v:0}}]}]};
 w.sync.choose={with:[['M','choose']],report:'M'};
 w.sync.drain={with:[['M','drain']],report:'M'};
 job.target.actors=[{id:'A',ports:{}},{id:'B',ports:{choose:'p:choose'}}];
 job.target.protocol={start:0,rows:[{grants:{B:1},events:[]},
   {grants:{},events:[{name:'native-drain',op:'drain',next:1}]}]};
 job.target.delivery.choose=['quiet','live'].map(raw=>({raw,
   alternatives:[reveal?[{actor:'B',report:raw,delay:0}]:[]]}));
 job.target.delivery.drain=[{raw:'done',alternatives:[[]]}];
 job.initial=job.initial.slice(0,1);
 job.specification.accept=true;
 image.actors={A:{start:0,rows:[node(null,null,{},true)]},
   B:{start:0,rows:[node('choose',1),node(null,null,{quiet:1,live:1},true)]}};
 return {job,image};
}
{
 const hidden=hiddenQuiescence(false);
 const c=checkOpenAssembly(hidden.job,hidden.image);
 assert.equal(c.status,'verified-open-assembly');assert.equal(c.maxSteps,2);
 const refused=installOpenAssembly(hidden.job,hidden.image);
 assert.equal(refused.status,'open-assembly-install-unresolved');
 assert.equal(refused.obligation,'terminal-observability');
 assert.equal(refused.reason,'quiescence is not determined by the driver trace');
 assert.deepEqual(refused.witness,{initial:[[],[]],trace:[{kind:'grant',name:'B',delivered:[[],[]]}]});
 // Distinguish semantic acceptance, genuine ambiguity, and search budget.
 const limited=installOpenAssembly(hidden.job,hidden.image,{maxObservationPairs:1});
 assert.equal(limited.status,refused.status);
 assert.equal(limited.reason,'terminal-observability pair budget exhausted');
 assert.equal(limited.witness,undefined);
 const visible=hiddenQuiescence(true);
 const quiet=installOpenAssembly(visible.job,visible.image);
 assert.equal(quiet.status,'ready');
 quiet.initialize([[],[]]);quiet.begin('grant','B');
 assert.equal(quiet.receive([[],['quiet']]).status,'done');
 const live=installOpenAssembly(visible.job,visible.image);
 live.initialize([[],[]]);live.begin('grant','B');
 assert.equal(live.receive([[],['live']]).status,'open');
 assert.equal(live.begin('event','native-drain').status,'awaiting-event-delivery');
 assert.equal(live.receive([[],[]]).status,'done');
 // Also check ambiguity at the initial cut, before any command.
 hidden.job.target.protocol.start=1;
 hidden.job.initial=[0,1].map(v=>({x:{v,valid:true,done:false},delivered:[[],[]]}));
 hidden.image.actors.B.start=1;
 assert.equal(checkOpenAssembly(hidden.job,hidden.image).status,'verified-open-assembly');
 assert.deepEqual(installOpenAssembly(hidden.job,hidden.image).witness,{initial:[[],[]],trace:[]});
}
if(process.argv[1]&&resolve(process.argv[1])===fileURLToPath(import.meta.url)){
let families=0,refutations=0;
for(let n=2;n<=5;n++)for(const p of permutations(Array.from({length:n},(_,i)=>i))){
 const {job,image}=family(p),accepted=checkOpenAssembly(job,image);
 assert.equal(accepted.status,'verified-open-assembly',JSON.stringify(accepted));assert.equal(accepted.maxSteps,3);
 for(const id of ['A','B']){const a=alone(job,image,id);assert.equal(checkOpenAssembly(a.job,a.image).status,'verified-open-assembly');}
 const hidden=family(p,{delivery:'mute'}),checked=checkOpenAssembly(hidden.job,hidden.image);
 // Independent direct interleaving calculation: A's stored reading is
 // invalid precisely when a nonfixed permutation lies between read/use.
 const expected=p.some((v,i)=>v!==i);
 assert.equal(checked.status,expected?'open-assembly-rejected':'verified-open-assembly');
 if(expected){assert.equal(checked.reason,'cut invariant violated');assert.ok(checked.witness.trace.length>=2);refutations++;}
 families++;
}
{
 const {job,image}=family([1,0]);
 const late=family([1,0],{delivery:'late'}).job;
 late.target.protocol={start:0,rows:[{grants:{A:1},events:[]},{grants:{B:2},events:[]},{grants:{A:3},events:[]},{grants:{},events:[]}]};
 const c=checkOpenAssembly(late,image);
 assert.equal(c.status,'open-assembly-rejected');assert.equal(c.reason,'cut invariant violated');
 const stream=installOpenAssembly(job,image);
 assert.equal(stream.status,'ready');assert.equal(stream.current().status,'awaiting-initial-delivery');
 assert.equal(stream.initialize([[],[]]).status,'open');
 assert.equal(stream.begin('grant','A').address,'p:read');
 assert.equal(stream.receive([['seen:0'],[]]).offers.find(x=>x.actor==='A').address,'p:use:0');
 assert.equal(stream.begin('grant','B').address,'p:permute');
 assert.equal(stream.receive([['changed:1'],[]]).offers.find(x=>x.actor==='A').address,'p:use:1');
 assert.equal(stream.begin('grant','A').address,'p:use:1');
 assert.equal(stream.receive([['settled'],[]]).status,'done');
 // Independent native state tracking for all schedules and initial values.
 for(const v of [0,1])for(const order of [['A','A','B'],['A','B','A'],['B','A','A']]){
   const r=installOpenAssembly(job,image);r.initialize([[],[]]);let x=v;
   for(const id of order){const cmd=r.begin('grant',id);let delivered=[[],[]];
     if(cmd.address==='p:read')delivered[0]=['seen:'+x];
     else if(cmd.address==='p:permute'){x=1-x;delivered[0]=['changed:'+x];}
     else {assert.equal(Number(cmd.address.slice('p:use:'.length)),x);delivered[0]=['settled'];}
     r.receive(delivered);
   }
   assert.equal(r.current().status,'done');
 }
 // Snapshots and global guard do not grant observations to local code.
 const r=installOpenAssembly(job,image);image.actors.A.rows[0].command='permute';
 job.worldDescription.modules.M.read.cases[0].outcomes[0].label='forged';
 r.initialize([[],[]]);assert.equal(r.begin('grant','A').address,'p:read');
 assert.equal(r.receive([['forged'],[]]).status,'outside-open-assembly-contract');
 assert.equal(r.begin('grant','B').status,'outside-open-assembly-contract');
}
{
 const {job,image}=family([1,0]);
 // The event is not a command either controller may suppress. It can
 // repeat while A awaits permission to issue its second command.
 job.target.protocol={start:0,rows:[{grants:{A:1,B:0},events:[]},
   {grants:{A:2,B:1},events:[{name:'external',op:'permute',next:1}]},
   {grants:{B:2},events:[]}]};
 job.specification.completion='safety';
 assert.equal(checkOpenAssembly(job,image).status,'verified-open-assembly');
 const r=installOpenAssembly(job,image);r.initialize([[],[]]);r.begin('grant','A');r.receive([['seen:0'],[]]);
 assert.equal(r.begin('event','external').status,'awaiting-event-delivery');
 assert.equal(r.receive([['changed:1'],[]]).offers.find(x=>x.actor==='A').address,'p:use:1');
 assert.equal(r.begin('grant','A').address,'p:use:1');r.receive([['settled'],[]]);
 r.begin('grant','B');assert.equal(r.receive([['changed:0'],[]]).status,'done');
 job.specification.completion='sure';
 const cycle=checkOpenAssembly(job,image);assert.equal(cycle.status,'open-assembly-rejected');
 assert.equal(cycle.reason,'reachable cycle prevents sure completion');assert.ok(cycle.cycle.length>0);
 const {job:j,image:i}=family([1,0],{delivery:'mute'});
 j.target.protocol=clone(job.target.protocol);j.specification.completion='safety';
 assert.equal(checkOpenAssembly(j,i).reason,'cut invariant violated');
}
{
 const {job,image}=family([1,0]);
 const bad=clone(image);bad.actors.B.rows[0].command='read';
 assert.equal(checkOpenAssembly(job,bad).status,'open-assembly-unresolved');
 const lack=clone(job);delete lack.target.delivery.permute;
 assert.equal(checkOpenAssembly(lack,image).status,'open-assembly-unresolved');
 assert.equal(checkOpenAssembly(job,image,{maxStates:1}).status,'open-assembly-unresolved');
 const stop=clone(image);stop.actors.A={start:0,rows:[node(null,null,{},true)]};
 // B's possible report is not erased just because A terminates early.
 assert.equal(checkOpenAssembly(job,stop).status,'open-assembly-rejected');
 const wait=clone(image);wait.actors.A.rows[0]=node(null,null);
 assert.equal(checkOpenAssembly(job,wait).status,'open-assembly-rejected');
}
{
 const {job,image}=family([1,0]);
 job.specification.accept=true;
 job.initial=[0,1].map(v=>({x:{v,valid:true,done:false},delivered:[['same:'+v],['same:'+v]]}));
 for(const id of ['A','B'])image.actors[id]={start:0,rows:[node(null,null,{'same:0':1,'same:1':1}),node(null,null,{},true)]};
 assert.equal(checkOpenAssembly(job,image).status,'verified-open-assembly');
 const r=installOpenAssembly(job,image);
 assert.equal(r.initialize([['same:0'],['same:1']]).status,'outside-open-assembly-contract');
}
process.stdout.write(JSON.stringify({status:'open-assembly-conformance-passed',families,refutations})+'\n');

if(process.argv.includes('--portable')){
 const dir=mkdtempSync(join(tmpdir(),'ss-open-'));
 try{
   const {job,image}=family([1,0]),main=fileURLToPath(new URL('./portable.mjs',import.meta.url));
   const j=join(dir,'job.json'),p=join(dir,'proposal.json'),a=join(dir,'artifact.json');
   writeFileSync(j,JSON.stringify(job));writeFileSync(p,JSON.stringify(image));
   const call=(args,input)=>spawnSync(process.execPath,[main,...args],{encoding:'utf8',input});
   const accepted=call(['accept',j,p]);assert.equal(accepted.status,0,accepted.stdout+accepted.stderr);writeFileSync(a,accepted.stdout);
   assert.equal(call(['check',j,a]).status,0);
   const lines=[{initial:[[],[]]},{grant:'A'},{delivered:[['seen:0'],[]]},{grant:'B'},
     {delivered:[['changed:1'],[]]},{grant:'A'},{delivered:[['settled'],[]]}].map(JSON.stringify).join('\n')+'\n';
   const ran=call(['run',j,a],lines);assert.equal(ran.status,0,ran.stdout+ran.stderr);
   const outputs=ran.stdout.trim().split('\n').map(JSON.parse);
   assert.deepEqual(outputs.filter(x=>x.status==='command').map(x=>x.address),['p:read','p:permute','p:use:1']);
   assert.equal(outputs.at(-1).status,'done');
   assert.notEqual(call(['compile',j]).status,0); // No solver claimed.
   const hidden=hiddenQuiescence(false),jh=join(dir,'hidden.json'),ph=join(dir,'hidden-proposal.json'),ah=join(dir,'hidden-image.json');
   writeFileSync(jh,JSON.stringify(hidden.job));writeFileSync(ph,JSON.stringify(hidden.image));
   const ahResult=call(['accept',jh,ph]);assert.equal(ahResult.status,0,ahResult.stdout+ahResult.stderr);
   writeFileSync(ah,ahResult.stdout);assert.equal(call(['check',jh,ah]).status,0);
   const rh=call(['run',jh,ah],JSON.stringify({initial:[[],[]]})+'\n');
   assert.equal(rh.status,1);assert.equal(JSON.parse(rh.stdout).status,'open-assembly-install-unresolved');
   writeFileSync(j,JSON.stringify(job)+'\n');
   const stale=call(['run',j,a],lines);assert.equal(JSON.parse(stale.stdout).status,'stale-job');
   assert.ok(!stale.stdout.includes('"status":"command"'));
 }finally{rmSync(dir,{recursive:true,force:true});}
 process.stdout.write('portable open assembly accepted, checked, dispatched and byte-bound\n');
}
}
export {family,hiddenQuiescence};
