// Structural conformance across a parameterized authored-law family. No
// assertions below count finite executions as proofs of recurrence.
import assert from 'node:assert/strict';
import {add,cmp,parse,show,zero} from '../interruptible-hybrid/source.mjs';
import {compileRecurrent,checkRecurrent,installRecurrent} from './synthesis.mjs';
import {checkOriginal,original} from './original.mjs';
import {read} from './source.mjs';

const wait=['wait'],move=['dispatch','move'],inspect=['dispatch','inspect'],repair=['dispatch','repair'];
const mkReport=(grants,delay='0',owner='client')=>({owner,delays:[delay],grants});
function law(n,options={}){
 const {merge=false,drift=false,shortGap=false,noGap=false,zeroWear=false,clock='none',arm=false}=options;
 const ids=Array.from({length:n},(_,i)=>'C'+i), H=6*n+3, rate=drift?'1/'+H:'0';
 const armAction=['arm','repair','1'];
 const spec=n=>({a:['-1','0'],b:String(-n)});
 const q=(velocity,rank=0,edges=[])=>({velocity,rank,edges});
 const k=(to,report,require=[],reset=null)=>({to,require,reset,report});
 const reset={matrix:[['0','0'],['0','1']],bias:['0','0']};
 const v=[zeroWear?'0':'1',rate];
 const components=Object.fromEntries(ids.map(id=>[id,{
    width:2,modes:{
      first:q(v),armed:q(v),second:q(v),
      covered:q(v,1,[{guard:{a:['1','0'],b:String(2*n)},to:'second',reset:null,report:'gauged'}])
    },
    invariant:[spec(6*n),{a:['0','-1'],b:'-1'}],
    reports:{needs:mkReport(arm?[armAction,move]:[repair,move]),leave:mkReport([move]),
      same:mkReport([repair,move]),done:mkReport([move]),gauged:mkReport([],null,'provider')},
    service:{inspect:{latencies:['1'],cases:{
         first:k('armed',merge?'same':'needs'),second:k('first',merge?'same':'leave'),covered:k('first',merge?'same':'leave')}},
      repair:{latencies:['1'],cases:{armed:k('covered','done',[],reset)}}}
 }]));
 const initial=[0,1].map(parity=>Object.fromEntries(ids.map((id,i)=>[id,{mode:(i+parity)%2?'first':'second',x:['0','0']}])));
 return {format:'recurrent-maintenance/v1',components,route:{stations:ids,legs:ids.map(()=>['1'])},initial,
   target:{clock,orders:[['guard','fire','commit','deliver']],start:[wait,move,inspect],
     arrival:mkReport([wait,move,inspect]),ports:{move:'route',inspect:'cover',repair:'service'},
     timers:arm?[armAction.slice(1)]:[],alarm:null},
   mission:{service:Object.fromEntries(ids.map(id=>[id,{
      maxGap:noGap?null:String((5+(arm?1:0))*n-(shortGap?1:0)),entryAge:'0',require:[spec(0)]
   }]))},
   lattice:{time:'1',components:Object.fromEntries(ids.map(id=>[id,{low:['0','0'],high:[String(6*n),'1'],step:['1','1/'+H]}]))}};
}

const opts={budget:4_000_000};
const needCompiled=(j,o=opts)=>{
  const r=compileRecurrent(j,o);
  assert.equal(r.status,'recurrent-compiled',JSON.stringify(r).slice(0,2400));
  assert.equal(checkRecurrent(j,r.artifact,o).status,'original-recurrent-verified');
  return r;
};
function collect(inst,count,entry=0){
   const run=inst.start(entry), trace=[];
   for(let i=0;i<count;i++)trace.push(run.next());
   return trace;
}
const metrics=[];
for(const n of [2,3,4]){
   const clock=n===3?{period:'4',bucket:'2'}:'none',j=law(n,{clock});
   const r=needCompiled(j);
   const install=installRecurrent(j,r.artifact,opts);assert.equal(install.status,'installed');
   for(const entry of [0,1]){
      const tr=collect(install,650,entry);
      assert(cmp(parse(tr.at(-1).at),parse('30'))>0,'driver physical time must continue across many tours');
      for(const id of j.route.stations){
         const t=tr.filter(e=>e.qualifying===id).map(e=>parse(e.at));
         assert(t.length>4);
         for(let i=1;i<t.length;i++)assert(cmp(t[i],add(t[i-1],parse(j.mission.service[id].maxGap)))<=0);
      }
   }
   assert.equal(compileRecurrent(law(n,{shortGap:true}),opts).status,'no-sure-recurrent-policy-in-exact-profile');
   assert.equal(compileRecurrent(law(n,{merge:true}),opts).status,'no-sure-recurrent-policy-in-exact-profile');
   const withheld=structuredClone(j);
   for(const c of Object.values(withheld.components))c.reports.needs.delays=['1/2'];
   assert.equal(compileRecurrent(withheld,opts).status,'recurrent-unresolved','off-lattice law is not an actual impossibility');
   metrics.push({sites:n,knowledge:r.knowledge,originalCuts:r.originalCuts,originalTransitions:r.originalTransitions,clock});
}

const unbounded=law(2,{noGap:true,zeroWear:true}),l=needCompiled(unbounded);
assert(Object.values(l.nativeGaps).every(g=>cmp(parse(g.between),zero)>0),'qualitative witness gives an exact physical-time gap');
const moving={format:l.artifact.program.format,role:'client',initial:0,rows:[{act:move,on:{arrival:0}}]};
const idle=checkOriginal(unbounded,moving,undefined,opts);
assert.equal(idle.status,'original-recurrent-rejected');
assert.match(idle.reason,/cycle omits qualifying repair/);assert(idle.cycle.length>0);
const forged=structuredClone(l.artifact);
for(const v of Object.values(forged.witness.nodes))v.fill(0);
assert.match(checkRecurrent(unbounded,forged,opts).reason,/rank fails/);
assert.equal(installRecurrent(unbounded,forged,opts).status,'refused-before-dispatch');

const normal=law(2),baseline=needCompiled(normal),drifting=law(2,{drift:true});
const d=checkOriginal(drifting,baseline.artifact.program,undefined,opts);
assert.equal(d.status,'original-recurrent-rejected',JSON.stringify(d));
assert.match(d.reason,/invariant over real flow/);
assert.equal(compileRecurrent(drifting,opts).status,'no-sure-recurrent-policy-in-exact-profile');
const traced=(src,p)=>{
  const N=original(read(src));let s=N.initial[0],pc=p.initial,w=0;const trace=[];
  for(;;){
     const e=N.all(s,s.offered===null?null:p.rows[pc].act)[0];
     assert(e.s);trace.push(e.event);
     if(e.event.kind==='commit'&&e.event.op==='move'&&++w===src.route.stations.length)
       return {trace,latent:show(e.s.c[0].x[1]),age:e.s.age.map(show)};
     if(e.s.seen!==null)pc=p.rows[pc].on[e.s.seen];s=e.s;
  }
};
const before=traced(normal,baseline.artifact.program),after=traced(drifting,baseline.artifact.program);
assert.deepEqual(before.trace,after.trace);assert.notEqual(before.latent,after.latent);
assert(d.trace.some(e=>cmp(parse(e.at),parse(before.trace.at(-1).at))>0));

const timed=law(2,{arm:true}),t=needCompiled(timed);
const tt=collect(installRecurrent(timed,t.artifact,opts),100);
assert(tt.some(e=>e.kind==='arm')&&tt.some(e=>e.kind==='fire'));
assert(tt.some(e=>e.kind==='commit'&&e.address==='service'));

const adverse=law(2);
adverse.route.legs[1]=['1','2'];
for(const a of Object.values(adverse.mission.service))a.maxGap='12';
const a=needCompiled(adverse);
assert(a.originalTransitions>a.originalCuts,'native gate covers multiple adversarial travel latencies');
assert.equal(compileRecurrent(law(2),{budget:1}).status,'recurrent-unresolved');
const waited=law(2);
for(const c of Object.values(waited.components))c.reports.needs.delays=['1'];
assert.equal(compileRecurrent(waited,opts).status,'no-sure-recurrent-policy-in-exact-profile');
assert.match(checkOriginal(waited,baseline.artifact.program,undefined,opts).reason,/gap|invariant/);

function timedCancellation(delay){
 const j=law(2,{noGap:true,zeroWear:true,arm:true}), arm=['arm','repair','2'], cancel=['cancel'];
 j.target.timers=[arm.slice(1)];
 j.target.orders=[['commit','fire','guard','deliver']];
 const guard=(b,to,report)=>({guard:{a:['0','0','1'],b},to,reset:null,report});
 for(const [id,C] of Object.entries(j.components)){
   C.width=3;
   C.invariant.forEach(h=>h.a.push('0'));
   for(const m of Object.values(C.modes)){
      m.velocity=[...m.velocity.slice(0,2),'0'];
      for(const e of m.edges)e.guard.a.push('0');
   }
   C.modes.armed={velocity:['0','0','1'],rank:2,edges:[guard('1','hold','hold')]};
   C.modes.hold={velocity:['0','0','1'],rank:1,edges:[guard('3','ready','ready')]};
   C.modes.ready={velocity:['0','0','0'],rank:0,edges:[]};
   C.reports.needs.grants=[arm];
   C.reports.hold=mkReport([wait,cancel],delay);
   C.reports.ready=mkReport([repair]);
   const clear={matrix:[['1','0','0'],['0','1','0'],['0','0','0']],bias:['0','0','0']};
   C.service.inspect.cases.first.reset=clear;
   C.service.repair.cases.ready={...C.service.repair.cases.armed,reset:clear};
   delete C.service.repair.cases.armed;
   j.mission.service[id].require[0].a.push('0');
   for(const x of j.initial)x[id].x.push('0');
   const d=j.lattice.components[id];d.low.push('0');d.high.push('3');d.step.push('1');
 }
 return j;
}
const early=timedCancellation('0'), late=timedCancellation('2'), p=needCompiled(early);
assert(p.artifact.program.rows.some(r=>r.act[0]==='cancel'),'timely actual callback changes an outstanding timer');
const ct=collect(installRecurrent(early,p.artifact,opts),200);
assert(ct.some(e=>e.kind==='cancel'&&e.effective)&&!ct.some(e=>e.kind==='fire'));
assert.equal(compileRecurrent(late,opts).status,'no-sure-recurrent-policy-in-exact-profile');
const stale=checkOriginal(late,p.artifact.program,undefined,opts);
assert.match(stale.reason,/irrevocable effect fails at commit/);
assert(stale.trace.some(e=>e.kind==='fire'));

console.log(JSON.stringify({status:'unbounded-recurrent-maintenance-conformance-passed',metrics,
  liveness:{originalCuts:l.originalCuts,rankNodes:Object.keys(l.artifact.witness.nodes).length,idleCycle:idle.cycle.length,gaps:l.nativeGaps},
  drift:{sameTourEvents:before.trace.length,firstHidden:after.latent,lateViolation:d.trace.at(-1).at},
  timed:{originalCuts:t.originalCuts,cancellationCuts:p.originalCuts,lateFailure:stale.reason}, adverse:{cuts:a.originalCuts,edges:a.originalTransitions}}));
