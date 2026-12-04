// Structural projections of the two existing test families. Neither native
// interpreter, its actual world inputs nor its synthesis search is replaced.
import assert from 'node:assert/strict';
import {rat as Q,rat,show,stable} from '../interruptible-hybrid/source.mjs';
import {readJob,FORMAT as TIMED,PROGRAM} from '../temporal-obligations/native-tape.mjs';
import {compileTemporal} from '../temporal-obligations/synthesis.mjs';
import {compile as compileRecurrent} from '../temporal-recurrent-maintenance/synthesis.mjs';
import {FORMAT as CYCLE} from '../temporal-recurrent-maintenance/source.mjs';
import {propose,replay,enumerateOriginal} from './binding.mjs';
import {compile,check,run,verifyImage} from './realization.mjs';
const p=(n,d=1)=>show(Q(BigInt(n),BigInt(d)));
const action=op=>['dispatch',op];
const view=(label,t)=>JSON.stringify(['report',label,t]);
function race(k,{profile='addressed',clock='exact',swap=false,unsafe=false}={}){
 // Parameterized exact guards and an urgent micro-chain. The two report
 // delays carry the same payload. Calculate physical response ages
 // analytically: early + {k,2k}, late + {3k,4k} (since trigger),
 // and a successful age must lie in [2k,3k].
 const set=v=>({rows:[['1','0'],['0','0']],bias:['0',p(v)]});
 const jump=(b,to,reset=null,report=null)=>({a:['1','0'],b:p(b),dwell:'0',to,reset,report});
 const mode=(instantRank,...edges)=>({velocity:['1','0'],instantRank,edges});
 const invoke=()=>({from:['ready'],require:[],to:'done',reset:set(1),report:null});
 const race={format:'interruptible-affine-race-v0',plant:{initial:[{mode:'entry',x:['0','0']}],
    modes:{entry:mode(4,jump(k,'opened',null,'signal')),opened:mode(3,jump(k,'checked',set(+unsafe))),
      checked:mode(2,jump(k,'ready',set(0))),ready:mode(1),done:mode(1,jump(5*k,'settled',null,'final')),settled:mode(0)},
    operations:{fast:invoke(),slow:invoke()}},
   target:{arm:[],dispatch:['fast','slow'],delays:[],operations:{fast:[p((swap?2:1)*k)],slow:[p((swap?1:2)*k)]},
     reportRoutes:{signal:['0',p(2*k)],final:['0']},alarmReport:null,orders:[['guard','fire','commit','deliver']],
     clock:profile==='single'?clock:'none'},
   specification:{deadline:p(6*k),invariant:[],goal:{modes:['settled'],predicates:[]}}};
 const lower={format:PROGRAM,role:'provider',initial:0,rows:[
   {act:['wait'],on:{[view('final',null)]:1}},{act:['finish'],on:{}}]};
 return {format:TIMED,profile,native:profile==='single'?race:
   {format:'timed-open-boundary/v1',race,addresses:{fast:'apply.fast',slow:'apply.slow'},host:{
      provider:{clock:'none',start:[['wait']],reports:{final:[['finish']]}},
      client:{clock,start:[['wait']],reports:{signal:[action('fast'),action('slow')]}}}},
   lower:profile==='single'?null:lower,clauses:[
     {id:'original-window',trigger:{kind:'guard',to:'opened'},response:{kind:'commit'},window:[p(2*k),p(3*k)],
       whilePending:[{a:['0','-1'],b:'0'}]},
     {id:'overlapping-window',trigger:{kind:'guard',to:'checked'},response:{kind:'commit'},window:[p(k),p(3*k)],
       whilePending:[{a:['1','0'],b:'0'}]},
   ]};
}
const q=(n,d=1)=>show(rat(BigInt(n),BigInt(d)));
const D=op=>['dispatch',op],report=(grants,delays=['0'])=>({owner:'client',delays,grants});
const idle=()=>({velocity:['0'],rank:0,edges:[]});
const reset={matrix:[['0']],bias:['0']}, service=(to,report)=>({to,report,require:[],reset});
const rule=(id,trigger,response,lo,hi,whilePending=[])=>({id,trigger,response,window:[lo,hi],whilePending});
const ev=(kind,fields={})=>({kind,...fields});
const repairAt=site=>ev('commit',{op:'repair',qualifying:site});
const inspectAt=site=>ev('commit',{op:'inspect',site});
const delivered=label=>ev('deliver',{label,owner:'client'});
function recurrent(n,k,{clock=false,retry=false}={}){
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
 return {format:CYCLE,native,chance:{initial:['1'],rows},maxMemory:1,
     rateFloors:Object.fromEntries(ids.map(id=>[id,retry?q(1,20*n*k):q(2,(6*n+5)*k)]))};
}
const opts={budget:5_000_000};
const omitted=(hole,from)=>({hole,from,recipient:'client'});
const fromSignal={kind:'guard',from:'entry',to:'opened'};
function timed(k,clock='exact'){
 const j=race(k,{clock,profile:'addressed'});
 j.clauses.push({id:'ActualOpenedReceipt',trigger:{kind:'guard',from:'entry',to:'opened'},
    response:{kind:'deliver',role:'client',label:omitted('Opened',fromSignal)},window:['0',p(2*k)],whilePending:[]});
 return j;
}
function recur(n,k){
 const j=recurrent(n,k,{clock:k>1}), R=j.native.mission.temporal.clauses;
 R[1].response.label=omitted('Cue',{kind:'commit',op:'inspect'});
 R.push(rule('SameCueStartsRepair',
   {kind:'deliver',owner:'client',label:omitted('Cue',{kind:'commit',op:'inspect',site:'C0'})},
   repairAt('C0'),p(3*k),p(3*k)));
 return j;
}
const used=[];
for(const [profile,j,explicit] of [
  ['addressed-race',timed(1),compileTemporal],['addressed-race',timed(2),compileTemporal],
  ['stochastic-recurrent',recur(2,1),compileRecurrent],['stochastic-recurrent',recur(3,2),compileRecurrent]
]){
 const outlined=propose(j);assert.equal(outlined.status,'forced-report-references',JSON.stringify(outlined));
 const r=replay(j,outlined.certificate);assert.equal(r.status,'forced-report-references',JSON.stringify(r));
 assert.deepEqual(enumerateOriginal(j).answers,[r.assignments]);
 // The entire native world, target, laws, and non-hole syntax stay as written.
 assert.deepEqual(r.completed.native.target??r.completed.native.race.target,j.native.target??j.native.race.target);
 assert.deepEqual(r.completed.chance,j.chance);
 const previous=explicit(r.completed,opts);
 const newer=compile(j,{certificate:outlined.certificate,...opts});
 assert.equal(newer.status,'partial-temporal-compiled',JSON.stringify(newer).slice(0,2300));
 assert.equal(check(j,newer.artifact,opts).status,'original-partial-temporal-verified');
 assert.deepEqual(newer.artifact.native,previous.artifact);
 if(profile==='addressed-race'){
   assert.equal(verifyImage(j,outlined.certificate,newer.artifact.native.program).status,'original-temporal-verified');
   const trace=run(j,newer.artifact,{schedule:[1]}).trace;
   assert(trace.some(x=>x.atom.kind==='deliver'&&x.atom.label==='signal'));
 }else{
   const raw=verifyImage(j,outlined.certificate,newer.artifact.native.rate.program,opts);
   assert.equal(raw.temporal.status,'original-temporal-prefix-closure');
   assert.equal(raw.rate.status,'original-rate-verified');
   const driver=run(j,newer.artifact,opts);
   assert.equal(driver.status,'stochastic-temporal-rate-installed');
   const actual=driver.start(0),seen=[];
   for(let i=0;i<50;i++)seen.push(actual.next(0));
   assert(seen.some(x=>x.kind==='deliver'&&x.label==='C0.cue'));
   assert(seen.some(x=>x.qualifying==='C0'));
 }
 used.push({profile,resolved:r.assignments});
}
const ambiguous=recur(2,1);
ambiguous.native.mission.temporal.clauses.pop();
const uncertain=propose(ambiguous);
assert.equal(compile(ambiguous,opts).status,'ambiguous-report-reference','solver success cannot decide a name');
assert.deepEqual(uncertain.domains.Cue,['C0.cue','C1.cue']);
assert.deepEqual(enumerateOriginal(ambiguous).answers,[{Cue:'C0.cue'},{Cue:'C1.cue'}]);
const conflict=recur(2,1),rules=conflict.native.mission.temporal.clauses;
rules[1].response.label.from.site='C1';
assert.equal(compile(conflict,opts).status,'no-admissible-report-reference');
assert.deepEqual(enumerateOriginal(conflict).answers,[]);

const original=timed(1,'none'),collision=structuredClone(original);
// Reuse the exact same physical guard schedule but let the done-guard
// also produce the real signal. Its next callback has the exact same
// delivered label/recipient/stamp as the first, with a different origin.
collision.native.race.plant.modes.done.edges[0].report='signal';
const forbidden=propose(collision);assert.equal(forbidden.status,'no-admissible-report-reference');
assert.equal(replay(collision,forbidden.certificate).status,'no-admissible-report-reference');
const key=Object.keys(forbidden.certificate.rows)[0];
assert.equal(forbidden.certificate.rows[key].signal.why,'foreign-origin');
const forged=structuredClone(forbidden.certificate);
forged.rows[key].signal={why:'member',origins:[stable(['guard','entry',0])]};
assert.equal(replay(collision,forged).status,'invalid-report-elaboration-certificate');
const falselyClassified=structuredClone(forbidden.certificate);
falselyClassified.rows[key].signal={why:'member',origins:[
    stable(['guard','done',0]),stable(['guard','entry',0])
].sort()};
assert.equal(replay(collision,falselyClassified).status,'invalid-report-elaboration-certificate');
const stale=propose(original).certificate;
assert.equal(replay(collision,stale).status,'invalid-report-elaboration-certificate');

// Direct original race witness. Each consumed queue here is a singleton
// with a unique actual production, so no FIFO provenance guess is needed.
const plain=structuredClone(collision);plain.clauses.pop();
const P=readJob(plain),seen=[];let node=P.start()[0],producer=null;
for(let i=0;i<25&&seen.length<2;i++){
    const a=node.wake==='client'?node.view===null?['wait']:['dispatch','slow']:null;
    const e=P.original(node,a)[0];
    assert(e&&!e.bad,e?.bad??'original event unavailable');const x=e.piece.atom;
    if(e.next.frame.mail.length>node.frame.mail.length){
       assert.equal(e.next.frame.mail.length,1);producer={from:x.from,to:x.to};
    }
    if(x?.kind==='deliver'&&x.label==='signal'){
       assert.equal(node.frame.mail.length,1);
       seen.push({view:e.next.view,producer});producer=null;
    }
    node=e.next;
}
assert.deepEqual(seen,[
 {view:view('signal',null),producer:{from:'entry',to:'opened'}},
 {view:view('signal',null),producer:{from:'done',to:'settled'}}
]);

const suppress=timed(1);suppress.native.race.target.reportRoutes.signal=[null];
assert.equal(propose(suppress).status,'no-admissible-report-reference');
const missing=timed(1);delete missing.native.race.plant.modes.entry.edges[0].report;
assert.equal(propose(missing).status,'missing-authoritative-report-law');
const optional=timed(1);optional.native.race.target.reportRoutes.signal=['0',null];
assert.equal(propose(optional).status,'forced-report-references','the signal name is determined, not its occurrence');
const unsolved=compile(optional,opts);
assert.equal(unsolved.status,'replayed-refs-but-native-build-not-certified');
assert.equal(unsolved.native.status,'no-policy-in-exact-temporal-profile');
const omittedCoverage=structuredClone(uncertain.certificate);
delete omittedCoverage.rows[Object.keys(omittedCoverage.rows)[0]]['C1.cue'];
assert.equal(replay(ambiguous,omittedCoverage).status,'invalid-report-elaboration-certificate');

console.log(JSON.stringify({status:'temporal-report-elaboration-conformance-passed',used,seen}));
