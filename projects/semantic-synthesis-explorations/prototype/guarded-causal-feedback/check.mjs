import assert from 'node:assert/strict';
import {rational as Q,add,show} from '../rational.mjs';
import {stable} from '../interruptible-hybrid/source.mjs';
import {elaborateWorldTables} from '../world-tables.mjs';
import {FORMAT,readSource,stateCell} from './source.mjs';
import {originalKernel,checkFeedback,checkFeedbackOriginal,runFeedback,directBest} from './original.mjs';
import {lowerFeedback} from './lowering.mjs';
import {compileFeedback} from './synthesis.mjs';

const I=x=>['in',x],old=x=>['old',x],xor=(a,b)=>['xor',a,b],not=x=>['not',x];
const eq=(x,y)=>['eq','B',x,y],lit=(s,v)=>['lit',s,v],sel=(x,y,z)=>['if',x,y,z];
const port=(c,p)=>['port',c,p],wire=(c,p,from)=>({to:[c,p],from});
const op=(name)=>({op:'act',name});
const type=(sort,term)=>({sort,term});
function family(n,d,{inverted=false,delay=0,suppress=false}={}){
 const pick=not(eq(I('act'),lit('Cmd','sample')));
 return {kind:FORMAT,world:{clock:'one-tick-per-authorized-command',
   sorts:{B:[false,true],R:['lo','hi'],Cmd:['sample','zero','one']},
   components:{
     A:{states:{h:'B'},inputs:{feedback:'B',effect:'B'},outputs:{bias:type('B',old('h')),
       drive:type('B',xor(xor(old('h'),I('feedback')),I('effect')))},next:{h:old('h')}},
     B:{states:{ready:'B',ok:'B',unsafe:'B'},inputs:{mem:'B',hint:'B',sense:'B',act:'Cmd'},outputs:{
       relay:type('B',I('mem')),opposite:type('B',not(I('mem'))),
       report:type('R',sel(xor(xor(I('hint'),I('mem')),I('sense')),lit('R','hi'),lit('R','lo')))},
       next:{ready:sel(pick,lit('B',false),lit('B',true)),
         ok:sel(pick,eq(I('mem'),eq(I('act'),lit('Cmd','one'))),lit('B',false)),
         unsafe:sel(pick,not(old('ready')),old('unsafe'))}}
   },
   commandInputs:{mode:'Cmd'},commands:{p:{mode:'sample'},z:{mode:'zero'},o:{mode:'one'}},
   draw:{scope:'fresh-joint-per-native-tick',fields:{n:'B',m:'B'},
     atoms:[false,true].flatMap(a=>[false,true].map(b=>({values:{n:a,m:b},mass:String(a===b?d:1)})))},
   wires:[wire('A','feedback',port('B',inverted?'opposite':'relay')),wire('A','effect',['draw','n']),
     wire('B','mem',['delay','loop']),wire('B','hint',port('A','bias')),
     wire('B','sense',['draw','m']),wire('B','act',['command','mode'])],
   registers:[{id:'loop',sort:'B',source:port('A','drive')}],report:port('B','report')},
   initial:[false,true].map(h=>({local:{A:{h},B:{ready:false,ok:false,unsafe:false}},registers:{loop:h},g:0,weight:'8'})),
   specification:{procedure:{op:'seq',terms:[...Array.from({length:n},()=>op('p')),{op:'choose',names:['z','o']}]},
     invariant:['not',['field',stateCell('B','unsafe'),'bool']],accept:true,
     score:['indicator',['field',stateCell('B','ok'),'bool']],floors:['12']},
   target:{ports:['p','z','o'].map(op=>({kind:'command',op,address:'act:'+op})),
     delivered:Object.fromEntries(['p','z','o'].map(op=>[op,['lo','hi'].map(raw=>({
       raw,report:op==='p'&&!suppress?raw:null,delay:op==='p'?delay:0}))]))}};
}
function ok(j){
 const r=compileFeedback(j);assert.equal(r.status,'feedback-compiled',JSON.stringify(r).slice(0,1600));
 assert.equal(checkFeedback(j,r.artifact).status,'original-feedback-verified');return r;
}
function fullProductAgreement(job){
 const m=readSource(job),a=lowerFeedback(job),b=lowerFeedback(job,{reverseTies:true});
 assert.equal(a.status,'derived-feedback-world');
 assert.deepEqual(a.job,b.job,'valid topological evaluation order must not alter the interpreted law');
 const parsed=elaborateWorldTables(a.job.worldDescription);assert.equal(parsed.status,'checked');
 const states=Object.entries(m.cells).reduce((xs,[k,s])=>xs.flatMap(x=>m.sorts[s].map(v=>({...x,[k]:v}))),[{}]);
 let rows=0;
 const masses=xs=>{
    const t=new Map();
    for(const {x,l,w} of xs){
      const k=stable([x,l]);t.set(k,t.has(k)?add(t.get(k),w):w);
    }
    return [...t].sort(([a],[b])=>a<b?-1:a>b?1:0).map(([k,v])=>[k,show(v)]);
 };
 for(const x of states)for(const op of Object.keys(m.W.commands)){
    const native=originalKernel(m,x,op).map(a=>({x:a.x,l:a.raw,w:a.weight}));
    const lowered=parsed.world.kernels[op](x).map(a=>({x:a.x,l:a.label,w:Q(a.n,a.d)}));
    assert.deepEqual(masses(lowered),masses(native));rows++;
 }
 return rows;
}
const metrics=[];
for(const [n,d] of [[2,4],[3,9],[4,15]]){
 const j=family(n,d),r=ok(j),original=show(Q(16n*BigInt(d),BigInt(d+1)));
 assert.deepEqual(r.value,[original]);
 assert.equal(directBest(j).value,original);
 const swapped=family(n,d,{inverted:true}),estimated=checkFeedbackOriginal(swapped,r.artifact.program);
 assert.equal(estimated.status,'original-feedback-floor-missed',JSON.stringify(estimated));
 assert.deepEqual(estimated.value,[show(Q(16n,BigInt(d+1)))]);
 assert.equal(runFeedback(swapped,r.artifact).status,'refused-before-dispatch');
 const newImage=ok(swapped);
 assert.deepEqual(newImage.value,[original]);assert.equal(directBest(swapped).value,original);
 const j0=runFeedback(j,r.artifact,{choices:[0,...Array(n+1).fill(0)]});
 const j1=runFeedback(swapped,newImage.artifact,{choices:[0,...Array(n+1).fill(0)]});
 assert.equal(j0.status,'original-feedback-completed');assert.equal(j1.status,'original-feedback-completed');
 assert.equal(j0.trace.length,n+1);assert.equal(j1.trace.length,n+1);
 assert.equal(j0.trace[0].delivered[0],'lo');
 assert.notDeepEqual(j0.trace,j1.trace);
 for(const changed of [family(n,1),family(n,d,{delay:1}),family(n,d,{suppress:true})]){
   const direct=directBest(changed);assert.equal(direct.value,'8');assert.equal(direct.meets,false);
   assert.equal(compileFeedback(changed).status,'unrealizable-within-source');
 }
 const lowDelay=family(n,d,{delay:1});lowDelay.specification.floors=['8'];
 const lowDrop=family(n,d,{suppress:true});lowDrop.specification.floors=['8'];
 const delayRun=runFeedback(lowDelay,ok(lowDelay).artifact),dropRun=runFeedback(lowDrop,ok(lowDrop).artifact);
 assert.deepEqual(delayRun.trace[0].delivered,[]);
 assert.equal(delayRun.trace[1].delivered.length,1);
 assert.ok(dropRun.trace.every(r=>r.delivered.length===0),'suppression is not postponement');
 const rows=fullProductAgreement(j)+fullProductAgreement(swapped);
 metrics.push({nativeTicks:n+1,declaredCoupling:d+'/'+(d+1),original,stale:estimated.value[0],
    independentOrLate:'8',comparedKernelRows:rows,checkedComplete:r.terminals});
}
const missing=family(2,4);delete missing.initial[0].registers;
assert.equal(compileFeedback(missing).status,'unresolved-feedback-law');
const duplicate=family(2,4);duplicate.world.wires.push(duplicate.world.wires[0]);
assert.equal(compileFeedback(duplicate).status,'ambiguous-feedback-wire');
const mismatch=family(2,4);mismatch.world.wires[0].from=port('B','report');
assert.equal(compileFeedback(mismatch).status,'invalid-feedback-source');
const instant=family(2,4);instant.world.registers=[];
instant.initial.forEach(a=>a.registers={});
instant.world.wires.find(w=>w.to.join('.')==='B.mem').from=port('A','drive');
assert.equal(compileFeedback(instant).status,'unresolved-instantaneous-feedback');
assert.equal(compileFeedback(family(2,4),{budget:1}).status,'feedback-analysis-unresolved');
assert.equal(compileFeedback(family(2,4),{checkBudget:1}).status,'feedback-candidate-not-certified');

const initial=family(2,4);
initial.specification.procedure.terms=initial.specification.procedure.terms.slice(-1);
initial.specification.floors=['8'];initial.initial=initial.initial.slice(0,1);
initial.initial[0].local.B.ready=true;
const oldImage=ok(initial).artifact.program;
const revised=structuredClone(initial);revised.initial[0].registers.loop=true;
assert.ok(checkFeedbackOriginal(revised,oldImage).value[0]==='0');
assert.ok(ok(revised).artifact.program.rows[0].port!==oldImage.rows[0].port);
console.log(JSON.stringify({status:'guarded-causal-feedback-conformance-passed',metrics}));
