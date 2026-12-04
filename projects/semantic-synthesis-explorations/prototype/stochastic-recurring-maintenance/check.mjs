// Structural conformance for recurrent local laws with joint outcomes and
// durations. Closed-form denominators below do not use either chain graph.
import assert from 'node:assert/strict';
import {add,cmp,mul,parse,rat,show,sub} from '../interruptible-hybrid/source.mjs';
import {compileRate} from './synthesis.mjs';
import {certifyNative,checkRate,installRate} from './checker.mjs';
import {digest,SOURCE} from './law.mjs';
import {checkOriginal as checkSure} from '../recurring-maintenance-synthesis/original.mjs';
const one=rat(1n),move=['dispatch','move'],inspect=['dispatch','inspect'],repair=['dispatch','repair'],arm=['arm','repair','2'];
const from=p=>parse(p),fraction=(a,b)=>show(rat(BigInt(a),BigInt(b)));
const report=(grant,delays=['0'])=>({owner:'client',delays,grants:grant});
const mode=(v='0',rank=0,edges=[])=>({velocity:[v],rank,edges});
const reset={matrix:[['0']],bias:['0']};
const op=(to,report,need=[])=>({to,report,require:need,reset});
const guard=(b,to,report)=>({guard:{a:['1'],b},to,reset,report});
const idle=(r,z)=>'idle_'+r+'_'+z;
const probe=(r,z)=>'probe_'+r+'_'+z;
const build=(n,{late=false,merge=false,strict=false,mix=false,missing=false,shorter=false}={})=>{
 const ids=Array.from({length:n},(_,i)=>'C'+i),idsOther=ids.slice(1);
 const phaseNames=mix?['Quick','Sticky']:['Quick'];
 const A={width:1,modes:{stale:mode()},reports:{settled:report([move])},
   invariant:[{a:['-1'],b:'-5'}],
   service:{inspect:{latencies:['1'],cases:{}},repair:{latencies:['1'],cases:{}}}};
 const weights=[];
 for(const r of phaseNames){
    for(const z of [0,1]){
       A.modes[idle(r,z)]=mode();
       const effects=[];
       for(const b of [0,1]){
          const l=merge?'cue':b===0?'ready':'hot';
          if(!A.reports[l])A.reports[l]=report([repair,arm],late&&b===1?['2']:['0','1']);
          const g=b===0?'ready_':'hot_',q=g+r+'_'+b;
          A.modes[q]=mode('1',1,[guard('5','stale',null)]);
          A.service.repair.cases[q]=op(idle(r,b),'settled',b===1?[{a:['1'],b:'3'}]:[]);
          effects.push(guard('1',q,l));
       }
       A.modes[probe(r,z)]=mode('1',2,effects);
       A.service.inspect.cases[idle(r,z)]=op(probe(r,z),null);
       const hot=z===0?parse('1/4'):parse('1/2'),R=[];
       for(const b of [0,1]){
          const mode=(b===0?'ready_':'hot_')+r+'_'+b, fam=merge?'cue':b===0?'ready':'hot';
          const p=b===0?sub(one,hot):hot;
          const delays=late&&b===1?[['2','1']]:b===0?[['0','3/4'],['1','1/4']]:[['0','1/4'],['1','3/4']];
          for(const [d,q] of delays)R.push({effect:{event:'guard',
             after:{locals:{C0:{mode}},mail:[['C0.'+fam,d]]}},p:show(mul(p,parse(q)))});
       }
       weights.push({when:{act:null,pos:0,locals:{C0:{mode:probe(r,z)}}},atoms:R});
       const long=r==='Sticky'?'3/4':'1/4';
       weights.push({when:{act:move,pos:0,locals:{C0:{mode:idle(r,z)}}},atoms:[
          {effect:{event:'dispatch',after:{actuator:['move',shorter?'2':'3']}},p:long},
          {effect:{event:'dispatch',after:{actuator:['move','1']}},p:show(sub(one,parse(long)))}
       ]});
    }
 }
 const small={width:1,modes:{idle:mode(),open:mode()},reports:{seen:report([repair]),settled:report([move])},invariant:[],
   service:{inspect:{latencies:['1'],cases:{idle:op('open','seen')}},
     repair:{latencies:['1'],cases:{open:op('idle','settled')}}}};
 const native={format:'recurrent-maintenance/v1',components:{C0:A,...Object.fromEntries(idsOther.map(id=>[id,small]))},
   route:{stations:ids,legs:ids.map((_,i)=>i===0?['1',shorter?'2':'3']:['1'])},
   initial:phaseNames.map(r=>({C0:{mode:idle(r,0),x:['0']},...Object.fromEntries(idsOther.map(id=>[id,{mode:'idle',x:['0']}]))})),
   target:{clock:'none',orders:[['guard','fire','commit','deliver']],start:[inspect],arrival:report([inspect]),
     ports:{move:'route',inspect:'inspect',repair:'repair'},timers:[arm.slice(1)],alarm:null},
   lattice:{time:'1',components:Object.fromEntries(ids.map(id=>[id,{low:['0'],high:[id==='C0'?'5':'0'],step:['1']}]))},
   mission:{service:Object.fromEntries(ids.map(id=>[id,{maxGap:null,entryAge:'0',require:[]}]))}};
 const d=67+36*(n-1)+(mix?12:0)-(late?3:0)-(shorter?(mix?9:3):0)-(strict?6:0);
 return {format:SOURCE,native,chance:{initial:mix?['9/10','1/10']:['1'],rows:missing?weights.slice(1):weights},
   maxMemory:1,rateFloors:Object.fromEntries(ids.map(id=>[id,fraction(12,d)]))};
};
const opts={budget:7_500_000};
const ok=j=>{
 const a=compileRate(j,opts);
 assert.equal(a.status,'stochastic-rate-compiled',JSON.stringify(a).slice(0,2000));
 assert.equal(checkRate(j,a.artifact,opts).status,'original-rate-verified');
 return a;
};
const summaries=[];
for(const n of [2,3]){
 const j=build(n), fast=ok(j), X=67+36*(n-1);
 assert.deepEqual(fast.classes.map(c=>c.rates),[Array(n).fill(fraction(12,X))]);
 assert(fast.artifact.program.rows.some(r=>r.act[0]==='arm'));
 const late=build(n,{late:true}), earlier=ok(late);
 assert(!earlier.artifact.program.rows.some(r=>r.act[0]==='arm'));
 assert.deepEqual(earlier.classes.map(c=>c.rates),[Array(n).fill(fraction(12,X-3))]);
 const bad=certifyNative(late,fast.artifact.program,opts);
 assert.equal(bad.status,'original-rate-rejected');
 assert.match(bad.reason,/irrevocable effect fails/);

 const joint=build(n,{mix:true}), accepted=ok(joint);
 const C=accepted.classes.slice().sort((a,b)=>cmp(from(b.rates[0]),from(a.rates[0])));
 assert.deepEqual(C.map(c=>c.rates[0]),[fraction(12,X),fraction(12,X+12)]);
 assert.deepEqual(C[0].reward,C[1].reward,'classes have the same reward per primitive epoch');
 assert(cmp(from(C[0].duration),from(C[1].duration))<0,'physical elapsed denominators must differ');
 const strict=build(n,{mix:true,strict:true}), rejected=certifyNative(strict,accepted.artifact.program,opts);
 assert.equal(rejected.status,'original-rate-rejected');assert.equal(rejected.classes.filter(c=>!c.passes).length,1);
 const mean=add(mul(from('9/10'),from(C[0].rates[0])),mul(from('1/10'),from(C[1].rates[0])));
 assert(cmp(mean,from(strict.rateFloors.C0))>0,'favorable expected sample rate must not hide a bad recurrent class');
 assert.equal(compileRate(strict,opts).status,'no-rate-policy-in-declared-memory-grammar');
 assert.equal(compileRate(build(n,{merge:true}),opts).status,'no-rate-policy-in-declared-memory-grammar');
 assert.equal(compileRate(build(n,{missing:true}),opts).status,'stochastic-recurrent-unresolved');

 const badWitness=structuredClone(accepted.artifact);
 badWitness.witness.pop();
 assert.equal(installRate(joint,badWitness,opts).status,'refused-before-dispatch');
 const inst=installRate(joint,accepted.artifact,opts);
 assert.equal(inst.status,'stochastic-rate-installed');
 for(const i of [0,1]){
    const driver=inst.start(i);let last='0',q=0;
    for(let k=0;k<210;k++){
       const e=driver.next(k%3===0?undefined:0);
       assert(cmp(from(e.at),from(last))>=0);last=e.at;q+=e.qualifying?1:0;
    }
    assert(q>=n*2);
 }
 const reweighted=structuredClone(joint);
 reweighted.chance.initial=['1/100','99/100'];
 const same=certifyNative(reweighted,accepted.artifact.program,opts);
 assert.equal(same.status,'original-rate-verified');
 assert.deepEqual(same.classes.map(c=>c.rates).sort(),accepted.classes.map(c=>c.rates).sort());
 const forged={...accepted.artifact,source:digest(strict)};
 assert.equal(installRate(strict,forged,opts).status,'refused-before-dispatch');
 summaries.push({n,originalCuts:accepted.originalCuts,callbackStates:accepted.callbackStates,
   classes:C.map(c=>({rate:c.rates[0],duration:c.duration,perEpoch:c.reward[0]})),falseMean:show(mean),strict:strict.rateFloors.C0,
   early:fast.classes[0].rates[0],late:earlier.classes[0].rates[0]});
}
// A genuinely received periodic stamp, not a solver-only hidden time,
// selects the timer within a single stochastic source. Every valid lap
// takes even elapsed time on either travel outcome, so a one-memory image
// can distinguish the two cooling statuses by the delivered phase alone.
const phaseJob=build(2), clockTarget=phaseJob.native.target, site0=phaseJob.native.components.C0;
clockTarget.clock={period:'2',bucket:'1'};
const armShort=['arm','repair','1'];
clockTarget.timers=[armShort.slice(1),arm.slice(1)];
phaseJob.native.route.legs[0]=['2','4'];
for(const c of Object.values(site0.service.repair.cases))c.require=[{a:['1'],b:'3'}];
for(const [q,x] of Object.entries(site0.modes))if(/^(ready|hot)_/.test(q))x.edges[0].guard.b='4';
site0.reports.ready.grants=[armShort,arm];site0.reports.hot.grants=[armShort,arm];
for(const row of phaseJob.chance.rows)if(row.when.act!==null)
  for(const a of row.atoms)a.effect.after.actuator[1]=a.effect.after.actuator[1]==='1'?'2':'4';
for(const id of Object.keys(phaseJob.rateFloors))phaseJob.rateFloors[id]='2/21';
const phaseImage=ok(phaseJob);
assert.deepEqual(phaseImage.classes[0].rates,['2/21','2/21']);
for(const r of phaseImage.artifact.program.rows)for(const [view,j] of Object.entries(r.on)){
  if(/^C0\\.(hot|ready)@/.test(view))
     assert.equal(phaseImage.artifact.program.rows[j].act[2],view.endsWith('@0')?'2':'1');
}
const blank=structuredClone(phaseJob);blank.native.target.clock='none';
assert.equal(compileRate(blank,opts).status,'no-rate-policy-in-declared-memory-grammar');
assert.equal(certifyNative(blank,phaseImage.artifact.program,opts).status,'original-rate-rejected');

// Positive stochastic service without support-level fairness. A native
// adversary that insists on the retry atom forever gets no repairs, even
// though every supported step is safe and physical time keeps advancing.
const redundant=build(2), R=redundant.native.components.C0;
R.reports.retry=report([inspect]);
for(const row of redundant.chance.rows)if(row.when.act===null){
   const mode=row.when.locals.C0.mode, enter=mode.replace('probe_','idle_');
   R.modes[mode].edges.push(guard('1',enter,'retry'));
   for(const a of row.atoms)a.p=show(mul(from('2/3'),from(a.p)));
   row.atoms.push({effect:{event:'guard',after:{locals:{C0:{mode:enter}},mail:[['C0.retry','0']]}},p:'1/3'});
}
for(const id of Object.keys(redundant.rateFloors))redundant.rateFloors[id]='12/115';
const retry=ok(redundant);
assert.deepEqual(retry.classes[0].rates,['12/115','12/115']);
const sure=checkSure(redundant.native,retry.artifact.program,undefined,opts);
assert.equal(sure.status,'original-recurrent-rejected');
assert.match(sure.reason,/cycle omits qualifying repair/);
console.log(JSON.stringify({status:'stochastic-recurrent-conformance-passed',summaries,phase:{cuts:phaseImage.originalCuts,rates:phaseImage.classes[0].rates},retry:{rate:retry.classes[0].rates[0],supportStarvationCycle:sure.cycle.length}}));
