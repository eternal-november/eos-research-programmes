import assert from 'node:assert/strict';
import {synthesizeEpistemicOpenAssembly as synth} from './epistemic-open-synthesis.mjs';
import {checkOpenAssembly,installOpenAssembly} from './open-assembly.mjs';
import {mkdtempSync,writeFileSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';

const B=[false,true], bit=(i,x)=>i===0?0:(x>>(i-1))&1;
const clone=structuredClone;
// Structural law family: m original cyclic grants, a native finite ordinal,
// nested report prefixes, and a law-dependent uncontrollable exit. Each local
// row cannot issue two distinct actions and must count actual addressed cuts.
function conformance(m,d,{late=false,spoiler=false}={}){
 const ids=Array.from({length:m},(_,i)=>'P'+i), X=Array.from({length:2**(m-1)},(_,i)=>i);
 const D=Array.from({length:d},(_,i)=>i+1), Y={};
 const ops={};
 const plain=(label,patch={})=>({when:{},outcomes:[{label,patch}]});
 function op(name,law){ops[name]=law;}
 const packets=(frame,x=null)=>ids.flatMap((actor,i)=>[
   ...Array.from({length:x===null?0:i},(_,j)=>({actor,report:'private:'+(j+1)+':'+bit(j+1,x),delay:0})),
   {actor,report:frame,delay:0}]);
 const delivery={};
 function direct(name,frame){delivery[name]=[{raw:'r',alternatives:[packets(frame)]}];}
 for(const [i,actor] of ids.entries()){
   const a=actor+':advance';
   op(a,{read:{k:'D'},write:{ok:'B'},cases:D.map(k=>({when:{k},outcomes:[{label:'r',patch:k===1?{ok:false}:{}}]}))});
   direct(a,'issue:'+actor);
   for(const b of [0,1]){
     const use=actor+':apply:'+b;
     op(use,{read:{k:'D',x:'X'},write:{ok:'B'},cases:D.flatMap(k=>X.map(x=>({
       when:{k,x},outcomes:[{label:'r',patch:k===1&&bit(i,x)===b?{}:{ok:false}}]})))});
     direct(use,'issue:'+actor);
   }
   Y[actor]={id:actor,ports:Object.fromEntries([a,actor+':apply:0',actor+':apply:1'].map(n=>[n,'port:'+n]))};
 }
 op('loop',{read:{k:'D'},write:{k:'D'},cases:D.map(k=>k===1?{when:{k},disabled:true}:
   {when:{k},outcomes:[{label:'r',patch:{k:k-1}}]})});
 direct('loop','cycle');
 op('seal',{read:{k:'D',x:'X'},write:{done:'B'},cases:D.flatMap(k=>X.map(x=>k!==1?{when:{k,x},disabled:true}:
   {when:{k,x},outcomes:[{label:'s'+x,patch:{done:true}}]}))});
 delivery.seal=X.map(x=>({raw:'s'+x,alternatives:[packets('closed',late?x:null)]}));
 if(spoiler){op('interfere',{read:{},write:{ok:'B'},cases:[plain('r',{ok:false})]});direct('interfere','cycle');}
 const protocol={start:0,rows:[
   ...ids.map((id,i)=>({grants:{[id]:i+1},events:i===0&&spoiler?[{name:'interfere',op:'interfere',next:0}]:[]})),
   {grants:{},events:[{name:'native:cycle',op:'loop',next:0},{name:'native:close',op:'seal',next:m+1}]},
   {grants:{},events:[]}
 ]};
 return {kind:'open-controller-assembly',worldDescription:{semantics:'support',sorts:{X,D,B},
   cells:{x:'X',k:'D',ok:'B',done:'B'},modules:{N:ops},bind:{N:{x:'x',k:'k',ok:'ok',done:'done'}},
   sync:Object.fromEntries(Object.keys(ops).map(op=>[op,{with:[['N',op]],report:'N'}]))},
   initial:X.map(x=>({x:{x,k:d,ok:true,done:false},
     delivered:ids.map((id,i)=>packets('start',late?null:x).filter(p=>p.actor===id).map(p=>p.report))})),
   target:{actors:Object.values(Y),protocol,delivery},
   specification:{invariant:['field','ok','bool'],accept:['field','done','bool'],completion:'sure'}};
}
function run(job,image,x){
 const m=job.target.actors.length,d=job.initial[x].x.k,machine=installOpenAssembly(job,image);
 assert.equal(machine.status,'ready');
 const frames=stamp=>job.target.actors.map(()=>[stamp]);
 let s=machine.initialize(job.initial[x].delivered);
 for(let k=d;k>0;k--){
   for(let i=0;i<m;i++){
     const actor='P'+i;
     s=machine.begin('grant',actor);
     assert.equal(s.status,'command',JSON.stringify(s));
     assert.equal(s.address,'port:'+actor+(k===1?':apply:'+bit(i,x):':advance'));
     s=machine.receive(frames('issue:'+actor));assert.equal(s.status,'open');
   }
   s=machine.begin('event',k===1?'native:close':'native:cycle');
   assert.equal(s.status,'awaiting-event-delivery');
   s=machine.receive(frames(k===1?'closed':'cycle'));
 }
 assert.equal(s.status,'done');
 return s;
}

const family=[];
let last,source;
for(const [m,d] of [[1,3],[2,1],[2,3],[3,3],[3,6]]){
 const job=conformance(m,d), result=synth(job);
 assert.equal(result.status,'epistemic-open-assembly-synthesized',JSON.stringify(result));
 assert.equal(result.checked.maxSteps,(m+1)*d);
 assert.equal(result.summary.initialKnowledgeRank,(m+1)*d);
 for(const x of job.initial.map((_,i)=>i))run(job,result.image,x);
 family.push({m,d,...result.summary});last=result;source=job;
}
assert.ok(family.at(-1).localRows.P2>family.at(-2).localRows.P2);
assert.ok(family.at(-1).localRows.P2>family.at(-1).localRows.P0);
// Both initial grants are real; either order is admitted. The existing
// queue produces an older private prefix ahead of a fresh packet.
const interleave=conformance(2,3);
interleave.target.protocol.rows[0].grants.P1=4;
interleave.target.protocol.rows.push({grants:{P0:2},events:[]});
interleave.target.delivery['P0:advance'][0].alternatives[0].push({actor:'P1',report:'older',delay:1});
interleave.target.delivery['P1:advance'][0].alternatives[0].splice(1,0,{actor:'P1',report:'fresh',delay:0});
const joint=synth(interleave);
assert.equal(joint.status,'epistemic-open-assembly-synthesized',JSON.stringify(joint));
function firstPair(order,swap=false){
 const mach=installOpenAssembly(interleave,joint.image);
 assert.equal(mach.initialize(interleave.initial[1].delivered).status,'open');
 let s;
 for(const actor of order){
   assert.equal(mach.begin('grant',actor).address,'port:'+actor+':advance');
   const all='issue:'+actor,hi=actor==='P1'?(order[0]==='P0'?['older','fresh']:['fresh']):[];
   if(swap)hi.reverse();
   s=mach.receive([[all],[...hi,all]]);
 }
 return s;
}
assert.equal(firstPair(['P0','P1']).status,'open');
assert.equal(firstPair(['P1','P0']).status,'open');
assert.match(firstPair(['P0','P1'],true).reason,/outside original joint law/);

const late=conformance(3,3,{late:true}), lost=synth(late);
assert.equal(lost.status,'no-policy-in-framed-hierarchy',JSON.stringify(lost));
// Independently exhaust just the forced decision on a two-tier reduction.
// With one cycle the high port must issue before seeing the private bit.
const earlySmall=conformance(2,1),lateSmall=conformance(2,1,{late:true});
const small=synth(earlySmall).image;
for(const op of ['P1:advance','P1:apply:0','P1:apply:1']){
 const adversarial=clone(small), high=adversarial.actors.P1;
 const route=high.rows[high.rows[high.start].on['private:1:0']].on.start;
 high.rows[high.start].on.start=route;
 high.rows.forEach((row,i)=>{row.on['private:1:0']??=i;row.on['private:1:1']??=i;});
 for(const row of high.rows)if(row.command!==null)row.command=op;
 assert.equal(checkOpenAssembly(lateSmall,adversarial).reason,'cut invariant violated');
}
const wrongActor=clone(last.image);
const p=wrongActor.actors.P2;
for(const row of p.rows)if(row.command==='P2:apply:1')row.command='P2:apply:0';
assert.equal(checkOpenAssembly(source,wrongActor).status,'open-assembly-rejected');
const replayChanged=clone(last.image);
for(const a of Object.values(replayChanged.actors))a.rows.forEach((row,i)=>{row.on.cycle??=i;});
assert.equal(checkOpenAssembly(conformance(3,6,{spoiler:true}),replayChanged).reason,'cut invariant violated');
assert.equal(synth(conformance(3,3,{spoiler:true})).status,'no-policy-in-framed-hierarchy');

const noTicks=clone(source);
noTicks.target.delivery.loop[0].alternatives=[[]];
const missing=synth(noTicks);
assert.equal(missing.status,'outside-framed-hierarchy',JSON.stringify(missing));
assert.match(missing.reason,/common closing report/);
const privateFork=clone(source);
privateFork.initial[0].delivered[2].splice(0,1);
const fork=synth(privateFork);
assert.equal(fork.status,'outside-framed-hierarchy',JSON.stringify(fork));
assert.match(fork.reason,/ordered projections/);
const stopHidden=clone(source);
for(const row of stopHidden.target.delivery.seal)row.alternatives=[source.target.delivery.loop[0].alternatives[0]];
assert.match(synth(stopHidden).reason,/determine native terminality/);
const hiddenGrant=clone(source);
for(const [op,rows] of Object.entries(hiddenGrant.target.delivery))
 if(op.startsWith('P2:'))for(const row of rows)for(const alt of row.alternatives)for(const packet of alt)
   packet.report='issue:P1';
assert.match(synth(hiddenGrant).reason,/which actor issued/);
const exhausted=synth(source,{maxPrescriptions:1});
assert.match(exhausted.reason,/budget exhausted/);
assert.equal(exhausted.status,'epistemic-open-synthesis-unresolved');

const sandbox=mkdtempSync(join(tmpdir(),'epistemic-open-'));
const start=join(sandbox,'job.json'),built=join(sandbox,'image.json'),
 portable=fileURLToPath(new URL('./portable.mjs',import.meta.url));
function cli(args,input){
 const r=spawnSync(process.execPath,[portable,...args],{encoding:'utf8',input});
 const values=r.stdout.trim().split('\n').filter(Boolean).map(JSON.parse);
 assert.ok(values.length,r.stderr);return {code:r.status,values,last:values.at(-1)};
}
try{
 writeFileSync(start,JSON.stringify(conformance(2,1)));
 const compile=cli(['compile',start]);assert.equal(compile.code,0,JSON.stringify(compile));
 writeFileSync(built,JSON.stringify(compile.last));
 assert.equal(cli(['check',start,built]).last.status,'verified-open-assembly');
 const steps=[{initial:[['start'],['private:1:1','start']]},{grant:'P0'},
   {delivered:[['issue:P0'],['issue:P0']]},{grant:'P1'},
   {delivered:[['issue:P1'],['issue:P1']]},{event:'native:close'},{delivered:[['closed'],['closed']]}];
 assert.equal(cli(['run',start,built],steps.map(JSON.stringify).join('\n')+'\n').last.status,'done');
 writeFileSync(start,JSON.stringify(late));
 assert.equal(cli(['compile',start]).last.status,'no-policy-in-framed-hierarchy');
 assert.equal(cli(['check',start,built]).last.status,'stale-job');
}finally{rmSync(sandbox,{recursive:true,force:true});}
console.log(JSON.stringify({status:'epistemic-open-synthesis-checks-passed',family,late:lost.status,
 missingCut:missing.reason,fork:fork.reason}));
