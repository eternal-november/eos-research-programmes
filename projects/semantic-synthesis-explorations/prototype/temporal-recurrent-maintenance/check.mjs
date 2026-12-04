// Structural checks on cyclic local-law families and their marked exact
// quotients. A run below checks the stream, not the infinite-time claim.
import assert from 'node:assert/strict';
import {add,cmp,parse,rat,show,sub,zero} from '../interruptible-hybrid/source.mjs';
import {compileRate} from '../stochastic-recurring-maintenance/synthesis.mjs';
import {openResidual,progress} from '../temporal-obligations/residual.mjs';
import {interpretTape} from '../temporal-obligations/occurrences.mjs';
import {compile,check,checkTemporalOriginal,inspectOriginal,install} from './synthesis.mjs';
import {readJob,FORMAT} from './source.mjs';
import {recenter} from './relative.mjs';

const q=(n,d=1)=>show(rat(BigInt(n),BigInt(d)));
const D=op=>['dispatch',op],report=(grants,delays=['0'])=>({owner:'client',delays,grants});
const idle=()=>({velocity:['0'],rank:0,edges:[]});
const reset={matrix:[['0']],bias:['0']}, service=(to,report)=>({to,report,require:[],reset});
const rule=(id,trigger,response,lo,hi,whilePending=[])=>({id,trigger,response,window:[lo,hi],whilePending});
const ev=(kind,fields={})=>({kind,...fields});
const repairAt=site=>ev('commit',{op:'repair',qualifying:site});
const inspectAt=site=>ev('commit',{op:'inspect',site});
const delivered=label=>ev('deliver',{label,owner:'client'});
function family(n,k,{clock=false,retry=false}={}){
 const h=String(k), ids=Array.from({length:n},(_,i)=>'C'+i),arm=['arm','repair',String(2*k)],cue0='C0.cue';
 const components=Object.fromEntries(ids.map((id,i)=>{
    const v=i===0?'1':'0',g=i===0?[D('repair'),arm]:[arm,D('repair')];
    return [id,{width:1,modes:{idle:idle(),open:{velocity:[v],rank:0,edges:[]}},
       reports:{cue:report(g,i===0&&!retry?['0',h]:['0']),settled:report([D('move')])},
       invariant:i===0?[{a:['-1'],b:String(-6*k)}]:[],
       service:{inspect:{latencies:[h],cases:{idle:service('open','cue')}},
         repair:{latencies:[h],cases:{open:service('idle','settled')}}}}];
 }));
 let rows=[{when:{act:null,pos:0,actuator:['inspect',h]},atoms:['0',h].map(d=>
    ({effect:{event:'commit',stage:{op:'inspect',site:'C0'},after:{mail:[[cue0,d]]}},p:'1/2'}))}];
 if(retry){
    const A=components.C0;
    A.service.inspect.cases.idle=service('probe',null);
    A.reports.retry=report([D('inspect')]);
    A.modes.probe={velocity:['1'],rank:1,edges:['open','idle'].map(to=>({guard:{a:['1'],b:h},to,reset,
       report:to==='open'?'cue':'retry'}))};
    rows=[{when:{act:null,pos:0,locals:{C0:{mode:'probe'}}},atoms:['open','idle'].map(mode=>
       ({effect:{event:'guard',after:{locals:{C0:{mode}}}},p:'1/2'}))}];
 }
 const R=[rule('AfterInspectionAndSafeWhilePending',inspectAt('C0'),repairAt('C0'),q(6*k-1,2),String(4*k),
      [{a:['-1'],b:String(-4*k)}]),
    rule('ActualReceipt',inspectAt('C0'),delivered(cue0),'0',h),
    rule('AcrossRouteWrap',ev('commit',{op:'move',pos:0}),inspectAt('C0'),h,h),
    rule('FireIsNotCompletion',ev('fire',{op:'repair'}),ev('commit',{op:'repair'}),h,h)];
 if(retry)R.splice(1,1); // There need not be a cue on each failed probe.
 const native={format:'recurrent-maintenance/v1',components,
   route:{stations:ids,legs:ids.map(()=>[h])},
   initial:[Object.fromEntries(ids.map(id=>[id,{mode:'idle',x:['0']}]))],
   target:{clock:clock?{period:String(2*k),bucket:h}:'none',orders:[['guard','fire','commit','deliver']],
      start:[D('inspect')],arrival:report([D('inspect')]),ports:{move:'route',inspect:'inspect',repair:'repair'},
      timers:[arm.slice(1)],alarm:null},
   lattice:{time:h,components:Object.fromEntries(ids.map(id=>[id,{low:['0'],high:[id==='C0'?String(6*k):'0'],step:[h]}]))},
   mission:{service:Object.fromEntries(ids.map(id=>[id,{maxGap:null,entryAge:'0',require:[]}])),
      temporal:{coordinates:[{site:'C0',axis:0}],clauses:R}}};
 return {format:FORMAT,native,chance:{initial:['1'],rows},maxMemory:1,
     rateFloors:Object.fromEntries(ids.map(id=>[id,retry?q(1,20*n*k):q(2,(6*n+5)*k)]))};
}
const opts={budget:5_000_000};
const good=j=>{
 const a=compile(j,opts);assert.equal(a.status,'stochastic-temporal-rate-compiled',JSON.stringify(a).slice(0,1600));
 assert.equal(check(j,a.artifact,opts).status,'original-joint-temporal-rate-verified');return a;
};
const nativePhase=[];
for(const [n,k,clock] of [[2,1,false],[3,1,false],[2,2,true]]){
 const job=family(n,k,{clock}),a=good(job),prob=q(2,(6*n+5)*k),img=a.artifact.rate.program;
 assert(a.classes.every(c=>c.rates.every(r=>r===prob)));
 const rateOnly=compileRate(readJob(job).base,opts);
 assert.equal(rateOnly.status,'stochastic-rate-compiled');
 const separate=inspectOriginal(job,rateOnly.artifact.program,opts);
 assert.equal(separate.rate.status,'original-rate-verified');
 assert.equal(separate.temporal.status,'original-temporal-duty-rejected');
 assert.equal(separate.temporal.witness.rule,'AfterInspectionAndSafeWhilePending');

 const lower=structuredClone(job);for(const id of Object.keys(lower.rateFloors))lower.rateFloors[id]=q(1,20*n*k);
 const slow=good(lower), stronger=inspectOriginal(job,slow.artifact.rate.program,opts);
 assert.equal(stronger.temporal.status,'original-temporal-prefix-closure');
 assert.equal(stronger.rate.status,'original-rate-rejected');
 assert.match(stronger.rate.reason,/class/);

 const tooSoon=structuredClone(job);tooSoon.native.mission.temporal.clauses[0].window[1]=q(8*k-1,2);
 assert.equal(checkTemporalOriginal(tooSoon,img,opts).witness.rule,'AfterInspectionAndSafeWhilePending');
 assert.equal(compile(tooSoon,opts).status,'no-joint-policy-in-declared-memory-grammar');
 const strongerFlow=structuredClone(job);strongerFlow.native.mission.temporal.clauses[0].whilePending[0].b=q(-3*k);
 assert.equal(checkTemporalOriginal(strongerFlow,img,opts).witness.place,'native-span-to-left-limit');
 const resetAtRoute=structuredClone(job);resetAtRoute.native.mission.temporal.clauses[2].window=['0','0'];
 assert.equal(checkTemporalOriginal(resetAtRoute,img,opts).witness.rule,'AcrossRouteWrap');
 const wrongOrder=structuredClone(job);
 wrongOrder.native.mission.temporal.clauses.push(rule('ReversedSameTime',delivered('C0.cue'),inspectAt('C0'),'0','0'));
 assert.equal(checkTemporalOriginal(wrongOrder,img,opts).witness.rule,'ReversedSameTime');
 assert.equal(install(wrongOrder,a.artifact,opts).status,'refused-before-dispatch');
 const rebound=structuredClone(a.artifact);
 rebound.source=readJob(wrongOrder).source; // Rate premises truly have not changed.
 const rejected=install(wrongOrder,rebound,opts);
 assert.equal(rejected.verdict.rate.status,'original-rate-verified');
 assert.equal(rejected.verdict.temporal.witness.rule,'ReversedSameTime');
 const driver=install(job,a.artifact,opts);
 assert.equal(driver.status,'stochastic-temporal-rate-installed');
 const run=driver.start(0);let last=zero,repairs=0;
 for(let i=0;i<100;i++){
    const step=run.next(0),at=parse(step.at);
    assert(cmp(at,last)>=0);last=at;
    if(step.qualifying)repairs++;
 }
 assert(repairs>n&&cmp(last,zero)>0);
 if(clock)assert(img.rows.some(r=>Object.keys(r.on).some(l=>l.endsWith('@0')||l.endsWith('@1'))));
 nativePhase.push({n,k,rate:prob,temporalCuts:a.temporalCuts,callbackCuts:a.callbackCuts});
}
const retry=family(2,1,{retry:true}),allowRetries=compileRate(readJob(retry).base,opts);
assert.equal(allowRetries.status,'stochastic-rate-compiled');
const chanceOnly=inspectOriginal(retry,allowRetries.artifact.program,opts);
assert.equal(chanceOnly.rate.status,'original-rate-verified');
assert.equal(chanceOnly.temporal.witness.reason,'response-window-closed');
assert.equal(compile(retry,opts).status,'no-joint-policy-in-declared-memory-grammar');
const unknown=family(2,1);unknown.native.target.clock='exact';
assert.equal(compile(unknown,opts).status,'stochastic-recurrent-unresolved');

// Exact shared residual vs direct occurrence enumeration on all short
// event words over two zero/positive durations. This is a unit check of
// duplicate and same-time semantics, not a bounded-time acceptance test.
const R=[{id:'A',trigger:{kind:'trig'},response:{kind:'answer'},min:zero,max:parse('1'),safe:[]},
    {id:'B',trigger:{kind:'both'},response:{kind:'both'},min:zero,max:parse('1/2'),safe:[]}];
let verifiedWords=0;
function compareWords(path,date,full,cut,depth){
 if(depth===0){
    const v=interpretTape(R,path,false);
    assert.equal(full.bad!==null,v.status==='bad-prefix');
    if(!full.bad){
       const shifts=Array.from(new Set(full.pending.map(p=>p.index+':'+show(sub(p.since,date))))).sort();
       assert.deepEqual(cut.pending.map(p=>p.index+':'+show(p.since)).sort(),shifts);
    }
    verifiedWords++;return;
 }
 for(const kind of ['trig','answer','both','other'])for(const dt of [zero,parse('1')]){
    const t=add(date,dt),p={t,x:[],l:[],r:[],atom:{kind}};
    const f=progress(R,full,p),g=cut.bad?cut:progress(R,cut,{...p,t:dt});
    assert.equal(f.bad!==null,g.bad!==null);
    compareWords(path.concat(p),t,f,g.bad?g:recenter(g,dt),depth-1);
 }
}
compareWords([],zero,openResidual(),openResidual(),4);
console.log(JSON.stringify({status:'recurrent-temporal-rate-conformance-passed',nativePhase,verifiedWords,
  supportStarvation:chanceOnly.temporal.witness.reason}));
