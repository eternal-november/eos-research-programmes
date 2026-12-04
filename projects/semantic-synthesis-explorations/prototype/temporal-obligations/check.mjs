import assert from 'node:assert/strict';
import {rat as Q,show,add,div,stable} from '../interruptible-hybrid/source.mjs';
import {compileHybrid} from '../interruptible-hybrid/compiler.mjs';
import {FORMAT,PROGRAM,readJob} from './native-tape.mjs';
import {compileTemporal} from './synthesis.mjs';
import {checkTemporal,checkTemporalOriginal,directTemporalFeasibility,interpretTape,runTemporal} from './original.mjs';
import {openResidual,progress,finish,pendingAt} from './residual.mjs';

const p=(n,d=1)=>show(Q(BigInt(n),BigInt(d)));
const action=op=>['dispatch',op];
const view=(label,t)=>JSON.stringify(['report',label,t]);
function family(k,{profile='addressed',clock='exact',swap=false,unsafe=false}={}){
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
 return {format:FORMAT,profile,native:profile==='single'?race:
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
function accept(j){
 const result=compileTemporal(j);assert.equal(result.status,'temporal-compiled',JSON.stringify(result));
 assert.equal(checkTemporal(j,result.artifact).status,'original-temporal-verified');return result;
}
const metrics=[];
for(const profile of ['single','addressed'])for(const k of [1,2,3]){
 const j=family(k,{profile}),r=accept(j),a=r.artifact.program;
 const row=a.rows[a.initial],early=view('signal',p(k)),late=view('signal',p(3*k));
 assert.deepEqual(row.act,['wait']);
 assert.deepEqual(a.rows[row.on[early]].act,action('slow'));
 assert.deepEqual(a.rows[row.on[late]].act,action('fast'));
 assert.equal(directTemporalFeasibility(j).winning,true);
 for(const [variant,age] of [[0,2],[1,3]]){
    const native=runTemporal(j,r.artifact,{schedule:[variant]});
    assert.equal(native.status,'native-temporal-completed');
    const f=native.trace.find(e=>e.atom?.kind==='commit');
    assert.equal(f.at,p((age+1)*k));
    assert.deepEqual(native.trace.filter(e=>e.at===p(k)&&e.atom?.kind==='guard').map(e=>e.atom.to),['opened','checked','ready']);
    assert.equal(f.post[1],'1','response may release its own interval invariant');
 }
 const rev=family(k,{profile,swap:true});
 const stale=checkTemporalOriginal(rev,a);
 assert.equal(stale.status,'original-temporal-rejected',JSON.stringify(stale));
 assert.equal(stale.witness.rule,'original-window');
 assert.equal(runTemporal(rev,r.artifact).status,'refused-before-dispatch');
 const b=accept(rev).artifact.program;
 assert.deepEqual(b.rows[b.rows[b.initial].on[early]].act,action('fast'));
 assert.deepEqual(b.rows[b.rows[b.initial].on[late]].act,action('slow'));
 const blind=family(k,{profile,clock:p(4*k)});
 assert.equal(compileTemporal(blind).status,'no-policy-in-exact-temporal-profile');
 assert.equal(directTemporalFeasibility(blind).winning,false);
 // Removing the new assertions is not the baseline contract. It serves
 // only as a comparison: both original plant goals were still reachable.
 if(profile==='single')assert.equal(compileHybrid(blind.native).status,'compiled');
 const broken=family(k,{profile,unsafe:true});
 const reset=checkTemporalOriginal(broken,a);
 assert.equal(reset.status,'original-temporal-rejected',JSON.stringify(reset));
 assert.equal(reset.witness.cut,'after-primitive');
 assert.equal(reset.witness.at,p(k));
 assert.equal(compileTemporal(broken).status,'no-policy-in-exact-temporal-profile');
 assert.equal(directTemporalFeasibility(broken).winning,false);
 metrics.push({profile,k,knowledgeStates:r.knowledgeStates,originalPrefixes:r.original.prefixes});
}
const small=family(1);
assert.equal(compileTemporal(small,{budget:1}).status,'timed-obligations-unresolved');
assert.equal(compileTemporal(small,{checkBudget:1}).status,'candidate-temporal-not-certified');
assert.equal(compileTemporal({...small,profile:'non-affine'}).status,'unsupported-temporal-interpretation');
const unknown=structuredClone(small);unknown.clauses[0].trigger.to='invented';
assert.equal(compileTemporal(unknown).status,'invalid-temporal-source');

// Interval laws over real primitives: reassociate every native run at
// every cut, and add interior flow cuts without introducing new events.
function originalTape(job,program,choice){
 const model=readJob(job),parts=[];let n=model.start()[0],pc=program.initial,i=0;
 for(;;){
   const r=program.rows[pc],ys=model.original(n,n.wake==='client'?r.act:null);
   const e=ys[ys.length===1?0:i++===0?choice:0];
   assert.ok(!e.bad);parts.push(e.piece);
   if(e.complete)return [model.R,parts];
   n=e.next;if(n.wake==='client'&&n.view!==null)pc=r.on[n.view];
 }
}
let cuts=0;
const fold=(R,q,ps)=>ps.reduce((a,piece)=>progress(R,a,piece),q);
const midpoint=(a,b)=>div(add(a,b),Q(2n));
function refinements(ps){
 return ps.flatMap(s=>{
   if(stable(s.t)===stable(s.from))return [s];
   const t=midpoint(s.from,s.t),y=s.x.map((u,i)=>midpoint(u,s.l[i]));
   return [{from:s.from,t,x:s.x,l:y,r:y,atom:null},{...s,from:t,x:y}];
 });
}
for(const profile of ['single','addressed'])for(const k of [1,2,3]){
 const j=family(k,{profile}),r=accept(j);
 for(const outcome of [0,1]){
   const [R,ps]=originalTape(j,r.artifact.program,outcome);
   const zs=refinements(ps),now=ps.at(-1).t,whole=fold(R,openResidual(),ps);
   assert.equal(finish(whole,now),null);
   assert.equal(interpretTape(R,ps,true).status,'satisfied');
   assert.deepEqual(fold(R,openResidual(),zs),whole);
   for(let i=0;i<zs.length;i++){
     const left=zs.slice(0,i),right=zs.slice(i),s=fold(R,openResidual(),left);
     assert.deepEqual(fold(R,s,right),whole);
     const trace=interpretTape(R,left,false);assert.equal(trace.status==='pending',s.pending.length>0);
     assert.deepEqual(trace.pending?.map(p=>[p.rule,p.trigger]),s.pending.map(p=>[p.rule,p.trigger]));
     ++cuts;
   }
 }
}
const segment=(s,t,kind)=>({from:Q(BigInt(s)),t:Q(BigInt(t)),x:[Q(0n)],l:[Q(0n)],r:[Q(0n)],atom:kind===null?null:{kind}});
const once=[{id:'causal',trigger:{kind:'pulse'},response:{kind:'pulse'},min:Q(0n),max:Q(0n),safe:[]}];
const one=fold(once,openResidual(),[segment(0,0,'pulse')]);
assert.deepEqual(pendingAt(one,Q(0n)),[{rule:'causal',trigger:1,age:'0',notBefore:'0',due:'0'}]);
assert.equal(finish(one,Q(0n)).reason,'settled-with-undischarged-obligation');
const two=progress(once,one,segment(0,0,'pulse'));assert.equal(two.pending.length,1);assert.equal(two.pending[0].trigger,2);
assert.equal(progress(once,two,segment(0,1,null)).bad.reason,'response-window-closed');
console.log(JSON.stringify({status:'temporal-obligations-conformance-passed',metrics,cuts}));
