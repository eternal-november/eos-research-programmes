import assert from 'node:assert/strict';
import {add,mul,sub,rat,show,parse,cmp,zero} from '../interruptible-hybrid/source.mjs';
import {FORMAT,PROGRAM,one} from './law.mjs';
import {compileStochasticRace,certifyStochasticRace,checkStochasticRace,runStochasticRace} from './synthesis.mjs';
const cp=structuredClone, b=[0,1];
const outcome=['settled'];
const reset=(index,coeff,value)=>{
 const I=Array.from({length:4},(_,i)=>Array.from({length:4},(_,k)=>String(i===k?1:0)));
 I[index]=coeff.map(String);
 const bias=['0','0','0','0'];bias[index]=String(value);
 return {rows:I,bias};
};
const constant=(index,c)=>reset(index,[0,0,0,0],c);
const pairLaw=(i,h)=>i?h:sub(one,h);
function family(rate,offset,q,r){
 const vel=(u=0)=>[String(rate),'0','0',String(u)];
 const edge=(time,to,reset,report)=>({a:['1','0','0','0'],b:String(time),dwell:'0',to,reset,report});
 const mode=(instantRank,edges=[],u=0)=>({instantRank,edges,velocity:vel(u)});
 const op=(from,to,reset,report)=>({from,require:[],to,reset,report});
 const early='1/8',late='5/8',risk=rat(3n,4n);
 const initial=b.map(i=>({mode:'Entry'+i,x:['0','-1','-1','0']}));
 const modes=Object.fromEntries([
    ...b.map(i=>['Entry'+i,mode(3,b.map(k=>edge(rate+offset,'Signal'+k,constant(1,k),'signal')))]),
    ...b.map(i=>['Signal'+i,mode(2,b.map(k=>edge(4*rate,'Ready'+k,constant(1,k),'gate')))]),
    ...b.map(i=>['Ready'+i,mode(1)]),
    ['Excess',mode(1,[edge(6*rate,'settled',constant(3,0),'done')],2)],
    ['settled',{...mode(0),velocity:['0','0','0','0']}]
 ]);
 const operations={primary:op(['Ready0','Ready1'],'settled',reset(2,[0,1,0,0],0),'done'),
   alternate:op(['Ready0','Ready1'],'settled',reset(2,[0,-1,0,0],1),'done'),
   boost:op(['Ready0','Ready1'],'Excess',constant(2,1),null)};
 const race={format:'interruptible-affine-race-v0',plant:{initial,modes,operations},
   target:{arm:['primary'],dispatch:['alternate','boost'],delays:['3'],
      operations:{primary:['2'],alternate:['1'],boost:['1']},
      reportRoutes:{signal:[early,late],gate:['0'],done:['0']},alarmReport:null,
      orders:[['guard','fire','commit','deliver']],clock:'none'},
   specification:{deadline:'7',invariant:[{a:['0','0','0','-1'],b:'-1'}],
      goal:{modes:outcome,predicates:[]}}};
 const native={format:'timed-open-boundary/v1',race,addresses:{primary:'shared/primary',alternate:'shared/alternate',boost:'shared/boost'},
   host:{provider:{clock:'none',start:[['wait']],reports:{done:[['finish']]}},
     client:{clock:'exact',start:[['arm','primary','3'],['wait']],
       reports:{signal:[['wait'],['cancel']],gate:[['wait'],['dispatch','alternate'],['dispatch','boost']]}}}};
 const on=JSON.stringify(['report','done',null]);
 const lower={format:PROGRAM,role:'provider',initial:0,rows:[{act:['wait'],on:{[on]:1}},{act:['finish'],on:{}}]};
 const chance={initial:['1/2','1/2'],rows:[
    ...b.map(i=>({mode:'Entry'+i,atoms:b.flatMap(j=>[early,late].map((d,l)=>({
      to:'Signal'+j,delivery:['signal',d],p:show(mul(pairLaw(i===j,risk),pairLaw(j!==l,q)))
    })))})),
    ...b.map(i=>({mode:'Signal'+i,atoms:b.map(j=>({
      to:'Ready'+j,delivery:['gate','0'],p:show(pairLaw(i===j,r))
    }))}))
 ]};
 const best=add(mul(q,r),mul(sub(one,q),sub(one,r)));
 const mission={modes:outcome,predicates:[{a:['0','0','1','0'],b:'1'}],floor:show(best)};
 return {source:{format:FORMAT,native,lower,chance,mission},best};
}
const table=[];
for(const [rate,offset,q,r] of [[2,0,rat(7n,8n),rat(7n,8n)],[3,1,rat(9n,10n),rat(4n,5n)],[5,2,rat(4n,5n),rat(9n,10n)]]){
 const {source,best}=family(rate,offset,q,r);
 const made=compileStochasticRace(source);
 assert.equal(made.status,'compiled-stochastic-timed',JSON.stringify(made));
 assert.equal(made.value,show(best));
 const artifact=made.artifact;
 assert.equal(checkStochasticRace(source,artifact).status,'native-timed-verified');
 // Exactly two signal stamps. Different instructions occur in the actual
 // live interval before timer fire, not as a post-return interpretation.
 const signalActions=artifact.program.rows.flatMap(row=>Object.entries(row.on).filter(([k])=>JSON.parse(k)[1]==='signal')
  .map(([k,m])=>[JSON.parse(k)[2],artifact.program.rows[m].act[0]]));
 assert.deepEqual(new Set(signalActions.map(x=>x[1])),new Set(['cancel','wait']));
 const completed=[];
 for(const z of b)for(const f of [0,1,2,3])for(const g of b){
   const run=runStochasticRace(source,artifact,{schedule:[z,f,g]});
   assert.equal(run.status,'native-timed-completed',JSON.stringify(run));
   const canceled=run.trace.find(t=>t.kind==='cancel');
   if(canceled){
     assert.equal(canceled.effect,'timer-removed');assert(!run.trace.some(t=>t.kind==='fire'));
     assert(run.trace.some(t=>t.kind==='dispatch'&&t.address==='shared/alternate'));
   }else assert(run.trace.some(t=>t.kind==='fire'));
   const commit=run.trace.find(t=>t.kind==='commit');assert.equal(commit.at,'5');
   completed.push(run);
 }
 const total=xs=>show(xs.reduce((p,x)=>add(p,parse(x.probabilityOfPath)),zero));
 assert.equal(total(completed),'1');
 assert.equal(total(completed.filter(x=>x.goal)),made.value);
 const times=(delays)=>delays.map(d=>show(add(rat(BigInt(rate+offset),BigInt(rate)),parse(d))));
 function scripted(start,choices,delays=['1/8','5/8']){
   const s=times(delays), key=(l,t)=>JSON.stringify(['report',l,t]), gate=key('gate','4');
   return {format:PROGRAM,role:'client',initial:0,rows:[
     {act:start,on:{[key('signal',s[0])]:1,[key('signal',s[1])]:2}},
     {act:choices[0],on:{[gate]:3}},{act:choices[1],on:{[gate]:4}},
     {act:choices[2],on:{}},{act:choices[3],on:{}}
   ]};
 }
 const hold=['wait'], arm=['arm','primary','3'], alt=['dispatch','alternate'], cancel=['cancel'], hot=['dispatch','boost'];
 function oracle(job,delays){
   let max=zero, count=0;
   for(const first of [hold,arm])for(const a of [hold,cancel])for(const b of [hold,cancel])
    for(const c of [hold,alt,hot])for(const d of [hold,alt,hot]){
     const result=certifyStochasticRace(job,scripted(first,[a,b,c,d],delays));
     if(result.status==='native-timed-verified'||result.status==='native-timed-floor-missed'){
        const v=parse(result.value);if(cmp(v,max)>0)max=v;
     }else assert.equal(result.status,'native-timed-safety-rejected',JSON.stringify(result));
     count++;
   }
   return {max:show(max),count};
 }
 const direct=oracle(source);assert.equal(direct.max,made.value);
 const sampled=runStochasticRace(source,artifact);
 assert.equal(sampled.status,'native-timed-completed',JSON.stringify(sampled));
 // Change the coupling and leave support, fixed-command outcome marginals,
 // actual guard-hit times, report-time marginals, and command topology intact.
 const neutral=family(rate,offset,rat(1n,2n),r).source;
 neutral.mission.floor=source.mission.floor;
 assert.deepEqual(neutral.native,source.native);
 const impossible=compileStochasticRace(neutral);
 assert.equal(impossible.status,'floor-unattainable-in-exact-timed-profile',JSON.stringify(impossible));
 assert.equal(impossible.best,'1/2');
 const neutralDirect=oracle(neutral);assert.equal(neutralDirect.max,'1/2');
 // Directly compare the distributions of actual delivered timestamps and
 // successful fixed-option completion; their JOINT law does change.
 function marginal(j,p){
   const yes=cp(j);yes.mission.floor='0';
   const proof=certifyStochasticRace(yes,p);
   assert.equal(proof.status,'native-timed-verified');
   const runs=[];
   for(const z of b)for(const f of [0,1,2,3])for(const g of b)
     runs.push(runStochasticRace(yes,proof.artifact,{schedule:[z,f,g]}));
   const ds=times(['1/8','5/8']);
   const isD=(x,d)=>x.trace.some(e=>e.kind==='deliver'&&e.label==='signal'&&e.at===d);
   return {time:ds.map(d=>total(runs.filter(x=>isD(x,d)))),value:proof.value,
      joint:ds.map(d=>total(runs.filter(x=>x.goal&&isD(x,d))))};
 }
 for(const fixed of [scripted(arm,[hold,hold,hold,hold]),scripted(hold,[hold,hold,alt,alt])]){
   const x=marginal(source,fixed),y=marginal(neutral,fixed);
   assert.deepEqual(x.time,['1/2','1/2']);assert.deepEqual(x.time,y.time);
   assert.equal(x.value,'1/2');assert.equal(x.value,y.value);assert.notDeepEqual(x.joint,y.joint);
 }

 const rebound=certifyStochasticRace(neutral,artifact.program);
 assert.equal(rebound.status,'native-timed-floor-missed',JSON.stringify(rebound));
 assert.equal(rebound.value,'1/2');assert.equal(rebound.sureSafe,true);
 const blind=cp(source);blind.native.host.client.clock='none';
 const compare=compileStochasticRace(blind);
 assert.equal(compare.status,'floor-unattainable-in-exact-timed-profile');
 assert.equal(compare.best,'1/2');
 // One tempting admissible command gives a successful terminal if only
 // the end-state is checked. The transient physical limit is violated.
 const boost=cp(artifact.program);
 boost.rows.find(r=>r.act[0]==='dispatch'&&r.act[1]==='alternate').act=['dispatch','boost'];
 const unsafe=certifyStochasticRace(source,boost);
 assert.equal(unsafe.status,'native-timed-safety-rejected',JSON.stringify(unsafe));
 assert.match(unsafe.reason,/continuous prefix/);
 const endOnly=cp(source);endOnly.native.race.specification.invariant=[];
 assert.equal(certifyStochasticRace(endOnly,boost).status,'native-timed-verified');
 // Both report stamps are still real and informative, but now
 // neither precedes irrevocable submission. Rebind their exact keys;
 // the original dispatcher, not source identity, rejects the old plan.
 const delayed=cp(source),delays=['17/8','19/8'];
 delayed.native.race.target.reportRoutes.signal=delays;
 for(const row of delayed.chance.rows)for(const a of row.atoms)
   if(a.delivery[0]==='signal')a.delivery[1]=delays[a.delivery[1]==='1/8'?0:1];
 const reboundLate=certifyStochasticRace(delayed,scripted(arm,[hold,cancel,hold,alt],delays));
 assert.equal(reboundLate.status,'native-timed-safety-rejected');
 assert.match(reboundLate.reason,/irrevocably/);
 const noTimelyPolicy=compileStochasticRace(delayed);
 assert.equal(noTimelyPolicy.status,'floor-unattainable-in-exact-timed-profile');
 assert.equal(noTimelyPolicy.best,'1/2');
 if(offset===0){
   const explicitZero=family(rate,offset,one,r).source;
   assert.equal(compileStochasticRace(explicitZero).value,show(r));
 }
 const stale=checkStochasticRace(neutral,artifact);assert.equal(stale.status,'native-timed-evidence-rejected');
 const forged=cp(artifact);forged.proof.find(w=>w.state===0).v='1';
 assert.equal(checkStochasticRace(source,forged).status,'native-timed-evidence-rejected');
 const missing=cp(source),row=missing.chance.rows[0];
 row.atoms.pop();row.atoms.forEach(a=>a.p='1/3');
 assert.equal(compileStochasticRace(missing).status,'stochastic-timed-unresolved');
 const missingMass=cp(source);missingMass.chance.rows[0].atoms[0].p='0';
 assert.equal(compileStochasticRace(missingMass).status,'stochastic-timed-unresolved');
 assert.equal(compileStochasticRace(source,{budget:1}).status,'stochastic-timed-unresolved');
 table.push({rate,offset,conditional:show(q),retention:show(r),value:made.value,neutral:impossible.best,
    beliefs:made.beliefs,native:made.nativeStates,positiveReplays:completed.length,nativePolicies:direct.count+neutralDirect.count});
}
console.log(JSON.stringify({status:'stochastic-interruptible-conformance-passed',families:table}));
