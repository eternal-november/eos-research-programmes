import assert from 'node:assert/strict';
import {checkOpenAssembly,installOpenAssembly} from './open-assembly.mjs';
import {family,hiddenQuiescence} from './check-open-assembly.mjs';

const clone=structuredClone;
const row=(command,after,on={},final=false)=>({command,after,on,final});
const field=name=>['field',name,'bool'];

// A register-family conformance extension: an issued operation creates a
// native owed bit and queues a labeled reply for a later completed effect.
// Both possible old register states remain hidden at the replacement cut.
function pendingAssembly(){
 const {job,image}=family([1,0]),w=job.worldDescription,p=w.modules.M;
 job.target.protocol={start:0,rows:[{grants:{A:1},events:[]},{grants:{B:2},events:[]},
   {grants:{A:3},events:[]},{grants:{},events:[]}]};
 w.cells.owed='B';w.bind.M.owed='owed';
 for(const i of job.initial)i.x.owed=false;
 p.read.write.owed='B';for(const c of p.read.cases)for(const o of c.outcomes)o.patch.owed=true;
 for(const r of job.target.delivery.read)r.alternatives[0][0].delay=1;
 job.specification.accept=['and',field('done'),['not',field('owed')]];
 for(const k of [0,1]){
   const base=p['use:'+k];
   base.read.owed='B';base.write.owed='B';
   for(const c of base.cases){c.when.owed=true;for(const o of c.outcomes)o.patch.owed=false;}
   for(const v of [0,1])base.cases.push({when:{v,owed:false},disabled:true});
   p['settle:'+k]=clone(base);
   for(const c of p['settle:'+k].cases)for(const o of c.outcomes??[])o.label='settled-v2';
   w.sync['settle:'+k]={with:[['M','settle:'+k]],report:'M'};
   job.target.actors[0].ports['settle:'+k]='p:settle:'+k;
   job.target.delivery['settle:'+k]=[{raw:'settled-v2',alternatives:[[{actor:'A',report:'settled-v2',delay:0}]]}];
 }
 // A declared operation with an unresolved delivery interpretation.
 p.unknown=clone(p['settle:0']);w.sync.unknown={with:[['M','unknown']],report:'M'};
 job.target.actors[0].ports.unknown='p:unknown';
 const changes={'changed:0':1,'changed:1':2},witness={'seen:0':1,'seen:1':2};
 const program={start:4,rows:[row(null,null,witness),
   row('settle:0',3,changes),row('settle:1',3,changes),
   row(null,null,{'settled-v2':4}),row(null,null,{},true)]};
 return {job,image,proposal:{actors:{A:{program,migrate:[0,0,1,2,3,4]}}}};
}
function live(job,image,authority,options={}){
 const m=installOpenAssembly(job,image,{...options,liveRevision:{authority,actors:['A']}});
 assert.equal(m.status,'ready',JSON.stringify(m));
 return m;
}
function startRead(m,authority){
 assert.equal(m.revisionCut(authority).status,'live-revision-refused');
 m.initialize([[],[]]);
 assert.equal(m.begin('grant','A').address,'p:read');
 assert.equal(m.revisionCut(authority).reason,'not at a completed active native cut');
 assert.equal(m.receive([[],[]]).status,'open');
 const cut=m.revisionCut(authority);assert.equal(cut.status,'live-revision-cut');assert.equal(cut.steps,1);
 return cut.ticket;
}
for(const v of [0,1]){
 const {job,image,proposal}=pendingAssembly(),authority=Symbol();
 const m=live(job,image,authority),t=startRead(m,authority);
 const cold=clone(image);cold.actors.A=clone(proposal.actors.A.program);
 assert.equal(checkOpenAssembly(job,cold).status,'open-assembly-rejected',
   'a replacement root must not be obtained by restarting its declared program');
 assert.equal(m.revise(Symbol(),t,proposal).reason,'missing live revision authority');
 const wrongOwner={actors:{B:{program:image.actors.B,migrate:[0,1]}}};
 assert.equal(m.revise(authority,t,wrongOwner).reason,'actor outside revision authority');
 const erase=clone(proposal);
 // Even a final row that can absorb the actual later labels may not
 // silently erase the effect debt in the pinned native specification.
 erase.actors.A.migrate[1]=4;
 erase.actors.A.program.rows[4].on={'seen:0':4,'seen:1':4,'changed:0':4,'changed:1':4};
 const bad=m.revise(authority,t,erase);
 assert.equal(bad.status,'live-revision-refused',JSON.stringify(bad));
 assert.equal(bad.reason,'terminal assertion violated');
 assert.equal(bad.obligation,'original-live-continuation');
 assert.equal(bad.counterexample.prefixSteps,1);
 assert.equal(bad.counterexample.suffix[0].name,'B');
 assert.ok(bad.counterexample.suffix[0].delivered[0][0].startsWith('seen:'));
 const one=clone(proposal);delete one.actors.A.program.rows[0].on['seen:1'];
 const contradictory=m.revise(authority,t,one);
 assert.equal(contradictory.reason,'local controller lacks an actual report branch');
 assert.equal(contradictory.counterexample.report,'seen:1'); // Still possible at the cut; not observed.
 const incomplete=clone(proposal);incomplete.actors.A.program.rows[1].command='unknown';
 assert.equal(m.revise(authority,t,incomplete).status,'live-revision-unresolved');
 assert.equal(m.current().offers.find(x=>x.actor==='B').address,'p:permute');
 const ok=m.revise(authority,t,proposal);
 assert.equal(ok.status,'live-revision-installed',JSON.stringify(ok));
 assert.equal(ok.fromStep,1);assert.equal(ok.check.maxSteps,2);
 assert.equal(ok.observability.status,'terminal-observable');
 // No provider event was issued by the switch. The untouched actor
 // still performs its original command and the actual old report follows.
 assert.equal(m.revisionCut(authority).status,'live-revision-refused');
 proposal.actors.A.program.rows[1].command='read'; // installed snapshot is frozen
 assert.equal(m.begin('grant','B').address,'p:permute');
 assert.equal(m.receive([['seen:'+v,'changed:'+(1-v)],[]]).status,'open');
 assert.equal(m.begin('grant','A').address,'p:settle:'+(1-v));
 assert.deepEqual(m.receive([['settled-v2'],[]]),{status:'done',steps:3});
}
{
 const {job,image,proposal}=pendingAssembly(),authority=Symbol();
 const m=live(job,image,authority),t=startRead(m,authority);
 m.begin('grant','B');
 assert.equal(m.revise(authority,t,proposal).reason,'not at a completed active native cut');
 m.receive([['seen:0','changed:1'],[]]);
 assert.equal(m.revise(authority,t,proposal).reason,'stale or foreign revision cut');
 assert.equal(m.begin('grant','A').address,'p:use:1'); // Old continuation intact.
 assert.equal(m.receive([['settled'],[]]).status,'done');
}
{
 const {job,image,proposal}=pendingAssembly(),authority=Symbol();
 const m=live(job,image,authority),t=startRead(m,authority);
 assert.equal(m.revise(authority,t,proposal).status,'live-revision-installed');
 m.begin('grant','B');
 assert.equal(m.receive([['changed:1'],[]]).status,'outside-open-assembly-contract',
   'omitting an inherited report is not a valid bypass of the original driver contract');
}
{
 const {job,image,proposal}=pendingAssembly(),authority=Symbol();
 const m=live(job,image,authority),t=startRead(m,authority);
 const reentrant={get actors(){
   const cmd=m.begin('grant','B');assert.equal(cmd.address,'p:permute');
   m.receive([['seen:0','changed:1'],[]]);return proposal.actors;
 }};
 assert.equal(m.revise(authority,t,reentrant).reason,'stale or foreign revision cut');
 assert.equal(m.begin('grant','A').address,'p:use:1');
}
{
 const {job,image}=hiddenQuiescence(false),authority=Symbol(),w=job.worldDescription;
 w.modules.M.normalize={read:{},write:{v:'D'},cases:[{when:{},outcomes:[{label:'normalized',patch:{v:0}}]}]};
 w.sync.normalize={with:[['M','normalize']],report:'M'};
 job.target.actors[0].ports.normalize='p:normalize';
 job.target.delivery.normalize=[{raw:'normalized',alternatives:[[]]}];
 job.target.protocol.rows[1].grants.A=2;job.target.protocol.rows.push({grants:{},events:[]});
 image.actors.A={start:0,rows:[row('normalize',1),row(null,null,{},true)]};
 const m=live(job,image,authority);m.initialize([[],[]]);m.begin('grant','B');m.receive([[],[]]);
 const t=m.revisionCut(authority).ticket;
 const candidate={actors:{A:{program:{start:0,rows:[row(null,null,{},true)]},migrate:[0,0]}}};
 const bad=m.revise(authority,t,candidate);
 assert.equal(bad.status,'live-revision-refused',JSON.stringify(bad));
 assert.equal(bad.obligation,'terminal-observability');
 assert.equal(bad.counterexample.suffix.length,0);
 assert.equal(m.begin('grant','A').address,'p:normalize');
 assert.equal(m.receive([[],[]]).status,'done');
}
{
 const {job,image}=pendingAssembly();
 const normal=installOpenAssembly(job,image);
 assert.equal(normal.status,'ready');
 assert.equal(normal.revise,undefined); // No implicit admin channel in the ordinary runner.
}
process.stdout.write('checked live handoff: unchanged issued prefix, inherited ordered reports and effect debt, authority and cut refusal, terminal observability\n');
