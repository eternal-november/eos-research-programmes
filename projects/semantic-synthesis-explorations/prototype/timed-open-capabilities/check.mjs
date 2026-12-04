import assert from 'node:assert/strict';
import {certifyTimedProvider, synthesizeTimedProvider, checkTimedProvider, compileTimedClient, checkTimedClient,
 checkOriginalTimedAssembly, checkTimedAssembly, runTimedAssembly} from './capability.mjs';
import {readBoundary, entries, advance, trajectoryEvidence} from './race.mjs';
const cp=structuredClone;
const op=(from,to,reset=null,report=null)=>({from:[from],require:[],to,reset,report});
const mark=i=>({rows:[['1','0','0'],['0','0','0'],['0','0','1']],bias:['0',String(i),'0']});
const T=(v,i)=>({a:['1','0','0'],b:String(2*v+i),dwell:'0',to:'offer',reset:null,report:'window'});
// Structural family: independent hidden class/stamp, continuous guard values,
// competing pending operation, post-guard lawful shared alteration.
function presentation(rate,offset,kind,{hidden=false}={}){
 const n=hidden?4:3,extend=a=>hidden?[...a,'0']:a;
 const lens=m=>m&&({rows:[...m.rows.map(extend),...(hidden?[['0','0','0','1']]:[])],bias:extend(m.bias)});
 const vel=v=>hidden?[String(v),'0','0',String(kind)]:[String(v),'0','0'];
 const window={...T(rate,offset),a:extend(T(rate,offset).a)};
 const race={format:'interruptible-affine-race-v0',
   plant:{initial:[0,1].map(i=>({mode:'approach',x:[String(-rate*i),'-1',String(i),...(hidden?[String(10+i)]:[])]})),
    modes:{
     approach:{velocity:vel(rate),instantRank:2,edges:[window]},
     offer:{velocity:vel(rate),instantRank:1,edges:[]},
     settled:{velocity:vel(0),instantRank:0,edges:[]}
    },
    operations:{mark0:op('offer','offer',lens(mark(0))),mark1:op('offer','offer',lens(mark(1))),service:op('offer','settled',null,'return')}
   },
   target:{arm:['service'],dispatch:['mark0','mark1'],delays:['4','5'],
    operations:{service:['1','2'],mark0:['1/8','1/4'],mark1:['1/8','1/4']},
    reportRoutes:{window:['0','1/16'],return:['0']},alarmReport:null,
    orders:[['guard','deliver','fire','commit'],['guard','fire','commit','deliver']],clock:'none'},
   specification:{deadline:'8',invariant:[{a:Array(n).fill('0'),b:'0'}],goal:{modes:['settled'],predicates:[]}}
 };
 // Timing variations are real laws: a window may arrive late while the
 // plant's trajectory and service-return payload/deadline remain unchanged.
 if(hidden)race.plant.operations.service.require=[{a:['0','0','0','-1'],b:String(-(11+6*kind))}];
 const address={mark0:'shared/mark0',mark1:'shared/mark1',service:'shared/service'};
 const host={
   provider:{clock:'none',start:hidden?[['wait'],['arm','service','5'],['arm','service','4']]:[['arm','service','5'],['arm','service','4']],
     reports:{return:[['finish']]}},
   client:{clock:'exact',start:[['wait']],reports:{window:[['wait'],['dispatch','mark0'],['dispatch','mark1']]}}
 };
 return {format:'timed-open-boundary/v1',race,host,addresses:address};
}
const request={invariant:[],goal:{modes:['settled'],predicates:[
 {a:['0','1','-1'],b:'0'},{a:['0','-1','1'],b:'0'}
]}};
function make(rate,offset,privateVelocity){
 const boundary=presentation(rate,offset,0),native=presentation(rate,offset,privateVelocity,{hidden:true});
 return {format:'timed-open-source/v1',native,boundary,retained:[0,1,2]};
}
const results=[];
for(const [r,g] of [[2,0],[3,1],[5,2]]){
 const j=make(r,g,1), p=synthesizeTimedProvider(j),c=compileTimedClient(j.boundary,request);
 assert.equal(p.status,'timed-provider-synthesized',JSON.stringify(p));
 assert.equal(c.status,'timed-client-compiled',JSON.stringify(c));
 assert.deepEqual(p.artifact.program.rows[0].act,['arm','service','4']);
 assert.equal(checkTimedProvider(j,p.artifact).status,'timed-provider-checked');
 assert.equal(checkTimedClient(j.boundary,c.artifact).status,'timed-client-checked');
 const gate=checkTimedAssembly(j,p.artifact,c.artifact);assert.equal(gate.status,'timed-open-assembly-checked',JSON.stringify(gate));
 for(const hidden of [0,1])for(const delivery of [0,1])for(const marking of [0,1])for(const service of [0,1]){
   const run=runTimedAssembly(j,p.artifact,c.artifact,{schedule:[hidden,delivery,marking,service]});
   assert.equal(run.status,'timed-native-completed',JSON.stringify(run));
   assert.equal(run.final[1],String(hidden));
   const event=run.trace.map(e=>e.kind);
   assert.deepEqual(event,['arm','wait','guard','deliver','dispatch','commit','fire','commit','deliver','finish','deadline']);
   assert.equal(run.trace[4].issuer,'client');assert.equal(run.trace[4].address,'shared/mark'+hidden);
   assert.equal(run.time,'8');
   assert.equal(run.trace[5].pendingOwner,'client');assert.equal(run.trace[7].pendingOwner,'provider');
 }
 // Different private vector field and initial fibre; original compiled client
 // remains byte-for-byte unchanged after checking a fresh provider.
 const replacement=make(r,g,7);replacement.native.race.plant.initial.forEach(x=>{x.x[3]='31';});
 assert.equal(checkTimedProvider(replacement,p.artifact).status,'timed-provider-evidence-rejected');
 // Check an independently supplied executable without invoking search.
 const supplied=certifyTimedProvider(j,p.artifact.program,trajectoryEvidence(j));
 assert.equal(supplied.status,'timed-provider-certified',JSON.stringify(supplied));
 assert.equal(supplied.artifact.closure,p.artifact.closure);
 replacement.native.host.provider.start=[['arm','service','5']];
 replacement.native.race.plant.operations.service.require[0].b='-80';
 const q=synthesizeTimedProvider(replacement);
 assert.equal(q.status,'timed-provider-synthesized',JSON.stringify(q));
 assert.notDeepEqual(q.artifact.program,p.artifact.program);
 assert.equal(checkTimedAssembly(replacement,q.artifact,c.artifact).status,'timed-open-assembly-checked');
 const run=runTimedAssembly(replacement,q.artifact,c.artifact);
 assert.equal(run.final[3],'87');assert.equal(run.final[1],'0');
 assert.equal(run.trace.find(e=>e.kind==='fire').at,'5');
 // Another independently authored assertion produces a different upper
 // program. Neither request appears in the lower synthesis input.
 const inverse={invariant:[],goal:{modes:['settled'],predicates:[
    {a:['0','1','1'],b:'1'},{a:['0','-1','-1'],b:'-1'}]}};
 const c2=compileTimedClient(j.boundary,inverse);
 assert.equal(c2.status,'timed-client-compiled',JSON.stringify(c2));
 assert.notDeepEqual(c2.artifact.program,c.artifact.program);
 assert.equal(checkTimedAssembly(j,p.artifact,c2.artifact).status,'timed-open-assembly-checked');
 assert.equal(checkTimedAssembly(replacement,q.artifact,c2.artifact).status,'timed-open-assembly-checked');
 assert.equal(runTimedAssembly(j,p.artifact,c2.artifact).final[1],'1');
 const forged=cp(p.artifact);forged.evidence[0].proof.groups.pop();
 assert.equal(checkTimedProvider(j,forged).status,'timed-provider-evidence-rejected');
 const wrongPort=cp(c.artifact);wrongPort.program.rows.filter(x=>x.act[0]==='dispatch').forEach(x=>{x.act[1]='mark0';});
 assert.notEqual(checkTimedClient(j.boundary,wrongPort).status,'timed-client-checked');
 const receipt=cp(p.artifact);receipt.closure='not-the-closure';
 assert.equal(checkTimedProvider(j,receipt).status,'timed-provider-evidence-rejected');
 // Same mark labels, but the loss of usable local time merges hidden cases.
 const unclocked=cp(j.boundary);unclocked.host.client.clock='none';
 assert.equal(compileTimedClient(unclocked,request).status,'client-not-certified-against-timed-boundary');
 const unresolved=synthesizeTimedProvider(j,{budget:1});assert.equal(unresolved.status,'timed-capability-unresolved');
 // Same return timing and payload, but the intermediate report is no longer
 // delivered before the shared operation has become irrevocably pending.
 const late=cp(j);late.native.race.target.reportRoutes.window=['2'];
 const lc=certifyTimedProvider(late,p.artifact.program);
 assert.equal(lc.status,'timed-native-rejected',JSON.stringify(lc));
 assert.match(lc.reason,/timed boundary mate/);
 const lcheck=checkOriginalTimedAssembly(late,p.artifact.program,c.artifact.program,request);
 assert.equal(lcheck.status,'timed-native-rejected');
 const lateInterface=cp(late.native); // compile a rival against its actual laws
 const lifted={...request,invariant:[],goal:{modes:['settled'],predicates:request.goal.predicates.map(h=>({...h,a:[...h.a,'0']}))}};
 lateInterface.host.provider.start=[['arm','service','4']];
 assert.equal(compileTimedClient(lateInterface,lifted).status,'client-not-certified-against-timed-boundary');
 // Same service commit times (latency shifted against timer fire).
 // The prior branch still gets the exact same window stamp, but now its
 // authorized dispatch collides with the in-flight operation.
 const pending=cp(j);pending.native.race.target.delays.unshift('1');
 pending.native.host.provider.start.push(['arm','service','1']);
 pending.native.race.target.operations.service=['4','5'];
 const early=cp(p.artifact.program);early.rows[0].act=['arm','service','1'];
 const bad=checkOriginalTimedAssembly(pending,early,c.artifact.program,request);
 assert.equal(bad.status,'timed-native-rejected',JSON.stringify(bad));
 assert.match(bad.reason,/already irrevocably/);
 const refuted=certifyTimedProvider(pending,early);assert.equal(refuted.status,'timed-native-rejected');
 // Both timer choices are admitted by B. At the later arm, the original
 // private continuous coordinate can violate the actual commit guard.
 const unsafe=cp(p.artifact.program);unsafe.rows[0].act=['arm','service','5'];
 const refusal=certifyTimedProvider(j,unsafe);assert.equal(refusal.status,'timed-native-rejected');
 assert.match(refusal.reason,/invalid in native commit state/);
 // A state reset can restore the deadline value without repairing a
 // continuous-time violation on the segment immediately before commit.
 const resetAtReturn=cp(j);
 for(const x of [resetAtReturn.native,resetAtReturn.boundary]){
    const n=x.race.plant.initial[0].x.length;
    x.race.plant.operations.service.reset={rows:Array.from({length:n},(_,i)=>Array.from({length:n},(_,k)=>i>0&&i===k?'1':'0')),bias:Array(n).fill('0')};
 }
 const plain=checkOriginalTimedAssembly(resetAtReturn,p.artifact.program,c.artifact.program,request);
 assert.equal(plain.status,'timed-execution-checked');
 const constrained={...request,invariant:[{a:['-1','0','0'],b:String(-5*r)}]};
 assert.equal(compileTimedClient(resetAtReturn.boundary,constrained).status,'client-not-certified-against-timed-boundary');
 const unsafeSegment=checkOriginalTimedAssembly(resetAtReturn,p.artifact.program,c.artifact.program,constrained);
 assert.equal(unsafeSegment.status,'timed-native-rejected',JSON.stringify(unsafeSegment));
 assert.match(unsafeSegment.reason,/continuous invariant/);
 const absent=cp(j);absent.native.host.provider.start=[['wait']];
 assert.equal(synthesizeTimedProvider(absent).status,'no-uniform-provider-for-timed-boundary');
 results.push({rate:r,offset:g,provider:p.knowledge,client:c.knowledge,native:gate.native.prefixes,replayed:16});
}
// Verify ties have the authored physical meaning: a cancel after a delivery
// can remove a still-live timer, never an already submitted actuator ticket.
{
 const j=make(2,0,1), b=j.native;
 b.race.target.delays.push('2');
 b.host.provider.start=[['arm','service','2']];
 b.host.client.reports.window=[['cancel']];
 const c=readBoundary(b),entry=entries(c)[0];
 const s=advance(c,entry,['arm','service','2'])[0].next;
 const t=advance(c,s,['wait'])[0].next;
 const k=advance(c,t)[0].next;
 const e=advance(c,k).find(e=>e.token.kind==='deliver');assert(e);
 const pre=advance(c,e.next,['cancel'])[0];
 assert.equal(pre.token.effect,'timer-removed');assert.equal(pre.next.frame.pending,null);
 const f=advance(c,k).find(e=>e.token.kind==='fire');assert(f);
 const l=advance(c,f.next).find(e=>e.token.kind==='deliver');assert(l);
 const post=advance(c,l.next,['cancel'])[0];
 assert.equal(post.token.effect,'no-live-timer');assert.notEqual(post.next.frame.pending,null);
}
console.log(JSON.stringify({status:'timed-open-capability-conformance-passed',families:results}));
