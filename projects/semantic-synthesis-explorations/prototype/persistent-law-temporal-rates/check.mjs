// Structural family over the existing exact stochastic maintenance
// profile. All moves still follow one given cycle. Law references
// couple physical and conditional rows; no table of joint paths is input.
import assert from 'node:assert/strict';
import {add,cmp,mul,parse,rat,show} from '../interruptible-hybrid/source.mjs';
import {FORMAT as TEMPORAL} from '../temporal-recurrent-maintenance/source.mjs';
import {FORMAT,admitted,digest,lawContext,offerTicket,read,same} from './source.mjs';
import {check,compile,inspectFamily,install} from './synthesis.mjs';
import {enumerateCommon} from './direct.mjs';
const q=(n,d=1)=>show(rat(BigInt(n),BigInt(d)));
const cmd=op=>['dispatch',op];
const param=parameter=>({parameter});
const report=(grants,delays=['0'])=>({owner:'client',grants,delays});
const idle={velocity:['0'],rank:0,edges:[]};
const service=(to,report)=>({to,report,require:[],reset:null});
const opts={budget:5_000_000};
function family(n,k){
 const ids=Array.from({length:n},(_,i)=>'C'+i),h=q(k),arm=['arm','repair',q(2*k)];
 const native={format:'recurrent-maintenance/v1',
   components:Object.fromEntries(ids.map((id,i)=>[id,{width:1,modes:{idle,open:idle},
     reports:{cue:report(i===0?[cmd('repair'),arm]:[cmd('repair')],i===0?[param('lag')]:['0']),
       settled:report([cmd('move')])},invariant:[],
     service:{inspect:{latencies:[h],cases:{idle:service('open','cue')}},
         repair:{latencies:[i===0?param('repair'):h],cases:{open:service('idle','settled')}}}}])),
   initial:[Object.fromEntries(ids.map(id=>[id,{mode:'idle',x:['0']}]))],
   route:{stations:ids,legs:ids.map((_,i)=>i===0?[h,param('longLeg')]:[h])},
   target:{clock:'none',orders:[['guard','fire','commit','deliver']],start:[cmd('inspect')],
      arrival:report([cmd('inspect')]),ports:{inspect:'native-inspect',repair:'native-repair',move:'native-move'},
      timers:[arm.slice(1)],alarm:null},
   lattice:{time:h,components:Object.fromEntries(ids.map(id=>[id,{low:['0'],high:['0'],step:[h]}]))},
   mission:{service:Object.fromEntries(ids.map(id=>[id,{maxGap:null,entryAge:'0',require:[]}])),
       temporal:{coordinates:[],clauses:[{id:'PhysicalResponse',
         trigger:{kind:'commit',op:'inspect',site:'C0'},response:{kind:'commit',op:'repair',qualifying:'C0'},
         window:[q(3*k),q(3*k)],whilePending:[]}]}}};
 const template={format:TEMPORAL,native,maxMemory:1,
   rateFloors:Object.fromEntries(ids.map(id=>[id,q(1,(3*n+4)*k)])),
   chance:{initial:['1'],rows:[{when:{act:cmd('move'),pos:0},
    atoms:[h,param('longLeg')].map(d=>({effect:{event:'dispatch',after:{actuator:['move',d]}},p:'1/2'}))}]}};
 const domain={axes:{lag:[0,k],repair:[k,2*k,3*k],longLeg:[3*k,5*k]},admitted:[
   {id:'earlyLongRepair',values:{lag:0,repair:3*k,longLeg:3*k}},
   {id:'lateShortRepair',values:{lag:k,repair:2*k,longLeg:5*k}},
   {id:'earlyFastRepair',values:{lag:0,repair:k,longLeg:3*k}}]};
 const offer={id:'regionalTiming',producer:'suppliedLaw',revision:'r1',axes:['repair']};
 const job={format:FORMAT,template,subject:{id:'cyclicNative',revision:'v1',entry:'original'},domain,offers:[offer],records:[]};
 job.records.push({id:'knownLatency',offer:offer.id,producer:offer.producer,revision:offer.revision,
   context:lawContext(job),phase:'before-native',box:{repair:[2*k,3*k]}});
 const proof={ticket:offerTicket(read(job),offer),record:'knownLatency',
   exclude:[{model:'earlyFastRepair',axis:'repair',path:'L',weights:['0','1','1']}]};
 return {job,proof};
}
function cue(J){
 const {L}=J;let s=L.N.initial[0];const labels=[];
 for(let i=0;i<15;i++){
   if(s.offered==='C0.cue')return {s,labels};
   const e=L.N.all(s,s.offered===null?null:cmd('inspect'))[0];
   assert(e&&!e.bad,e?.bad??'no original cue step');
   if(e.event.label)labels.push(e.event.label);s=e.s;
 }
 throw Error('native cue prefix did not close');
}
const records=[];
for(const [n,k] of [[2,1],[2,2],[3,1]]){
 const {job,proof}=family(n,k),m=read(job);
 const broad=compile(job,opts);
 assert.equal(broad.status,'no-common-policy-in-declared-memory-grammar');
 assert.equal(enumerateCommon(job,opts).status,'direct-no-common-policy');
 // All three isolated original jobs have a controller. This is a genuine
 // common-information obstruction, not one impossible admitted source.
 for(const id of m.original){
    const only=structuredClone(job);only.domain.admitted=only.domain.admitted.filter(a=>a.id===id);
    only.offers=[];only.records=[];
    assert.equal(compile(only,opts).status,'persistent-temporal-rate-compiled');
 }
 const result=compile(job,{...opts,evidence:proof});
 assert.equal(result.status,'persistent-temporal-rate-compiled',JSON.stringify(result).slice(0,2100));
 const {artifact,scope}=result;assert.deepEqual(scope,['earlyLongRepair','lateShortRepair']);
 assert.deepEqual(admitted(m,proof,{original:true}),scope);
 assert.deepEqual(result.ratesByLaw,{earlyLongRepair:[Array(n).fill(q(1,(3*n+3)*k))],
    lateShortRepair:[Array(n).fill(q(1,(3*n+4)*k))]});
 const oracle=enumerateCommon(job,{...opts,evidence:proof});
 assert.equal(oracle.status,'direct-common-policy');
 assert.equal(inspectFamily(job,oracle.program,{...opts,evidence:proof}).status,'original-family-candidate-certified');
 const outside=inspectFamily(job,artifact.program,opts);
 assert.equal(outside.judgments.earlyFastRepair.temporal.status,'original-temporal-duty-rejected');
 assert.equal(check(job,artifact,opts).status,'original-persistent-law-verified');
 // No member id in any emitted command, report-key, or control row.
 assert(!m.original.some(id=>JSON.stringify(artifact.program).includes(id)));
 const runtime=install(job,artifact,opts);
 assert.equal(runtime.status,'persistent-temporal-rate-installed');
 assert.equal(runtime.start('earlyFastRepair').status,'outside-accepted-law-scope');
 for(const id of scope){
   const h=runtime.start(id,0);assert.equal(h.status,'admitted-fixed-native-run');
   let repairs=0;for(let i=0;i<80;i++)if(h.driver.next(0).qualifying)repairs++;
   assert(repairs>n);
 }
 const widened=structuredClone(artifact);widened.evidence=null;
 assert.equal(install(job,widened,opts).status,'refused-before-deployment');
 const late=structuredClone(job);late.records[0].phase='after-native';
 assert.equal(compile(late,{...opts,evidence:proof}).status,'premature-law-evidence');
 const foreign=structuredClone(job);foreign.records[0].producer='otherIssuer';
 assert.equal(compile(foreign,{...opts,evidence:proof}).status,'unqualified-law-evidence');
 const arithmetic=structuredClone(proof);arithmetic.exclude[0].weights=['1','0','1'];
 assert.equal(compile(job,{...opts,evidence:arithmetic}).status,'invalid-law-evidence-proof');
 const stricter=structuredClone(job),floor=q(4,k*(12*n+14)); // strictly between the two true rates
 for(const id of Object.keys(stricter.template.rateFloors))stricter.template.rateFloors[id]=floor;
 const failed=inspectFamily(stricter,artifact.program,{...opts,evidence:proof});
 assert.equal(failed.judgments.earlyLongRepair.rate.status,'original-rate-verified');
 assert.equal(failed.judgments.lateShortRepair.temporal.status,'original-temporal-prefix-closure');
 assert.equal(failed.judgments.lateShortRepair.rate.status,'original-rate-rejected');
 const favorable=add(mul(parse('3/4'),parse(q(1,(3*n+3)*k))),mul(parse('1/4'),parse(q(1,(3*n+4)*k))));
 assert(cmp(favorable,parse(floor))>0,'a contrived high-mean prior cannot discharge the per-law floor');
 assert.equal(compile(stricter,{...opts,evidence:proof}).status,'no-common-policy-in-declared-memory-grammar');

 // An independently reconstructed mixed-prefix comparison, NOT a
 // general implemented adversarial scheduler. Take the early cue's
 // real prefix, then permit the other repair latency at the same
 // physical state, callback, relative timers and actual report.
 const X=m.scopes.get('earlyLongRepair').J,Y=m.scopes.get('lateShortRepair').J;
 const x=cue(X),y=cue(Y);
 assert(same(X.L.normalized(x.s),Y.L.normalized(y.s)));
 assert.deepEqual(x.labels,y.labels);
 assert.equal(show(x.s.at),q(k));assert.equal(show(y.s.at),q(2*k));
 const splice=structuredClone(job);
 splice.domain.admitted=[{id:'unadmittedSplice',values:{lag:0,repair:2*k,longLeg:3*k}}];
 splice.offers=[];splice.records=[];
 const Z=read(splice).scopes.get('unadmittedSplice').J,z=cue(Z);
 assert(same(Z.L.normalized(z.s),X.L.normalized(x.s)));
 // Once issued, repair's real native successor and commitment law
 // coincide with the late-short member, not the early cue's member.
 assert(same(Z.L.step(z.s,cmd('repair'))[0].effect,Y.L.step(y.s,cmd('repair'))[0].effect));
 const mixed=inspectFamily(splice,artifact.program,opts);
 assert.equal(mixed.judgments.unadmittedSplice.temporal.status,'original-temporal-duty-rejected');
 assert.equal(compile(splice,opts).status,'no-common-policy-in-declared-memory-grammar');
 records.push({n,k,scope,rates:result.ratesByLaw,mixed:mixed.judgments.unadmittedSplice.temporal.witness.reason});
}
const incomplete=family(2,1).job;
incomplete.domain.admitted=incomplete.domain.admitted.slice(0,2);
incomplete.template.chance.rows=[];
incomplete.records=[];
assert.equal(compile(incomplete,opts).status,'persistent-law-analysis-unresolved');
assert.equal(enumerateCommon(family(2,1).job,{...opts,limit:1}).status,'direct-common-enumeration-unresolved');
console.log(JSON.stringify({status:'persistent-law-temporal-rates-conformance-passed',records}));
