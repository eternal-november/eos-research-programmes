import assert from 'node:assert/strict';
import {parse,show,rat,cmp,sub,add,mul} from '../interruptible-hybrid/source.mjs';
import {one} from '../stochastic-interruptible-interaction/law.mjs';
import {compileStochasticRace} from '../stochastic-interruptible-interaction/synthesis.mjs';
import {cells,constant,linear,linProduct,minus,signAt} from './quadratic.mjs';
import {SOURCE,read,nativeJob,issueOf,directFixedValue} from './native.mjs';
import {deriveArgumentCells,compileRationalHeld,checkRationalHeld,recheckExactArgument,runRationalHeld} from './synthesis.mjs';

const Q=(n,d=1)=>rat(BigInt(n),BigInt(d)),qs=(n,d=1)=>show(Q(n,d)),bits=[0,1],cp=structuredClone;
const aff=(base,gain='1')=>({base,gain});
const coord=(h,p,l,shift='0')=>{
 const negShift=show(sub(Q(0),parse(shift)));
 const velocity=[aff(negShift),aff(negShift),aff('0','0')];
 return {format:SOURCE,environment:{
    entry:['0','0','0'],branches:bits.flatMap(latent=>bits.map(cue=>({
       begin:['0','0',String(latent)],velocity,hold:aff(shift),report:'cue'+cue,
       weight:show(mul(Q(1,2),latent===cue?p:sub(one,p)))
    }))),
    corrections:[{port:'driver/zero',rows:[['0','0','0'],['0','1','-1'],['0','0','1']],bias:['0','0','0']},
      {port:'driver/one',rows:[['0','0','0'],['0','1','1'],['0','0','1']],bias:['0','-1','0']}]
  },target:{argument:{port:'driver/hold',min:'1/10',max:'2',latency:'1'},correctionLatency:'1',deadline:'6',
    menus:{cue0:[0,1],cue1:[0,1]}},
  mission:{safe:[{a:['-1','0','0'],b:show(sub(Q(0),h))}],goal:[{a:['0','1','0'],b:show(l)}],floor:show(p)}};
};
const supportChoices=s=>s.target.menus.cue0.flatMap(a=>s.target.menus.cue1.map(b=>r=>r==='cue0'?a:b));
function directOpt(input,u){
 const j=read(input);
 let best=null;
 for(const policy of supportChoices(input)){
   const v=directFixedValue(j,u,policy);
   if(v!==null&&(best===null||cmp(v,best)>0))best=v;
 }
 return best===null?null:show(best);
}

// Independent arithmetic controls: equal minimal polynomials normalized,
// roots separated inside a small interval, zero and singleton boundaries.
const square=linProduct(linear(Q(0),Q(1)),linear(Q(0),Q(1)));
const split=minus(square,constant(Q(2)));
const other=minus(square,constant(Q(20001,10000)));
const ss=cells([split,other,minus(constant(Q(0)),split)],Q(1),Q(2),()=>{});
assert.equal(ss.filter(e=>e.kind==='irrational-face').length,2);
assert.equal(ss.find(e=>e.kind==='irrational-face'&&signAt(split,e.test)===0).test.side,1);
assert(ss.some(e=>e.kind==='open-cell'&&signAt(split,e.test)>0&&signAt(other,e.test)<0));

const matrix=[];
for(const [lo,hi,p,shift] of [[Q(2,100),Q(3,100),Q(7,8),'0'],[Q(1,50),Q(27,1000),Q(4,5),'1/20'],
                              [Q(24,1000),Q(31,1000),Q(5,6),'1/50']]){
 const input=coord(hi,p,lo,shift),grid=Array.from({length:20},(_,i)=>Q(i+1,10));
 assert(grid.every(u=>{const v=directOpt(input,u);return v===null||cmp(parse(v),p)<0;}));
 const made=compileRationalHeld(input);
 assert.equal(made.status,'rational-held-compiled',JSON.stringify(made));
 assert.equal(made.value,show(p));
 assert.equal(made.argumentCell.kind,'open-cell');
 assert.equal(checkRationalHeld(input,made.artifact).status,'original-rational-held-verified');
 assert.equal(directOpt(input,parse(made.artifact.issue.argument)),show(p));
 const stats=deriveArgumentCells(input);
 assert.equal(stats.status,'exact-held-argument-cells');
 for(const cell of stats.cells.filter(e=>e.sample!==undefined)){
   const u=parse(cell.sample);
   assert.equal(directOpt(input,u),cell.value);
   const j=nativeJob(read(input),u);j.mission.floor='0';
   const n=compileStochasticRace(j);
   if(cell.value===null)assert.equal(n.status,'no-safe-policy-in-exact-timed-profile',JSON.stringify(n));
   else{
     assert.equal(n.status,'compiled-stochastic-timed',JSON.stringify(n));
     assert.equal(n.value,cell.value);
   }
 }
 const runs=[0,1,2,3].map(i=>runRationalHeld(input,made.artifact,made.artifact.issue,{schedule:[i]}));
 assert(runs.every(r=>r.status==='native-rational-held-completed'),JSON.stringify(runs.filter(r=>r.status!=='native-rational-held-completed')));
 const tags=runs.map(r=>r.trace.find(e=>e.argument!==undefined));
 assert(tags.every(t=>t.address===made.artifact.issue.address&&t.argument===made.artifact.issue.argument));
 assert.equal(new Set(runs.flatMap(r=>r.trace.filter(e=>e.kind==='dispatch'&&e.address.startsWith('driver/')).map(t=>t.address))).size,3);
 const total=xs=>show(xs.reduce((a,r)=>add(a,parse(r.probabilityOfPath)),Q(0)));
 assert.equal(total(runs),'1');assert.equal(total(runs.filter(r=>r.goal)),show(p));
 const early=recheckExactArgument(input,issueOf(read(input),Q(1,10)),made.artifact.program);
 assert.equal(early.status,'native-timed-floor-missed',JSON.stringify(early));
 const hot=recheckExactArgument(input,issueOf(read(input),Q(2)),made.artifact.program);
 assert.equal(hot.status,'native-timed-safety-rejected',JSON.stringify(hot));
 assert.match(hot.reason,/continuous prefix/);
 const scoreOnly=cp(input);scoreOnly.mission.safe=[];
 const separate=recheckExactArgument(scoreOnly,issueOf(read(scoreOnly),Q(2)),made.artifact.program);
 assert.equal(separate.status,'native-timed-verified',JSON.stringify(separate));
 assert.equal(separate.value,'1');
 const wrong=runRationalHeld(input,made.artifact,issueOf(read(input),Q(2)));
 assert.equal(wrong.status,'refused-before-held-argument-dispatch');
 const counterfeit=cp(made.artifact);counterfeit.value='1';
 assert.equal(checkRationalHeld(input,counterfeit).status,'invalid-rational-held-artifact');
 const newTarget=cp(input);newTarget.target.clock='exact';
 assert.equal(compileRationalHeld(newTarget).status,'rational-held-unresolved');
 assert.equal(compileRationalHeld(input,{budget:1}).status,'stochastic-timed-unresolved');
 const reduced=cp(input);reduced.environment.corrections[1].bias[0]='1';
 const bad=compileRationalHeld(reduced);
 assert.equal(bad.status,'no-policy-in-resolved-held-argument-profile',JSON.stringify(bad));
 assert.equal(bad.bestRational,'1/2');
 const weaker=cp(reduced);weaker.mission.floor='1/2';
 assert.equal(compileRationalHeld(weaker).status,'rational-held-compiled');
 matrix.push({interval:[show(lo),show(hi)],shift,issued:made.artifact.issue.argument,score:made.value,gridSize:grid.length,...made.stats});
}
const irrational=coord(Q(1,50),Q(7,8),Q(1,50)),x=compileRationalHeld(irrational);
assert.equal(x.status,'no-exact-rational-argument-at-floor',JSON.stringify(x));
assert.equal(x.bestRational,'0');assert.equal(x.bestReal,'7/8');assert.equal(x.realWitness.region,'irrational-face');
const rational=coord(Q(1,49),Q(7,8),Q(1,49));
rational.target.deadline='15/7';
const k=compileRationalHeld(rational);
assert.equal(k.status,'rational-held-compiled',JSON.stringify(k));assert.equal(k.artifact.issue.argument,'1/7');
assert.equal(k.argumentCell.kind,'rational-face');
const tooLate=cp(rational);tooLate.target.deadline='214/100';
const no=compileRationalHeld(tooLate);
assert.equal(no.status,'no-policy-in-resolved-held-argument-profile',JSON.stringify(no));
assert.equal(no.bestRational,'0');assert.equal(no.bestReal,'0');
assert.equal(runRationalHeld(tooLate,k.artifact,k.artifact.issue).status,'refused-before-held-argument-dispatch');
// Different unsafe deadline cells can have different actually delivered
// views. Preserve the arrival boundary separately from terminal timing.
const horizon=coord(Q(5),Q(7,8),Q(1,50));
horizon.target.deadline='13/5';
const t=compileRationalHeld(horizon);
assert.equal(t.status,'rational-held-compiled',JSON.stringify(t));
const h=deriveArgumentCells(horizon);
assert(h.cells.some(c=>c.kind==='rational-face'&&c.sample==='3/5'));
assert(h.cells.some(c=>c.kind==='rational-face'&&c.sample==='8/5'));
const misses=[Q(1),Q(17,10)].map(u=>recheckExactArgument(horizon,issueOf(read(horizon),u),t.artifact.program));
assert(misses.every(x=>x.status==='native-timed-safety-rejected'));
assert(misses[0].trace.some(e=>e.kind==='deliver'&&e.label?.startsWith('cue')));
assert(!misses[1].trace.some(e=>e.kind==='deliver'&&e.label?.startsWith('cue')));
console.log(JSON.stringify({status:'rational-held-argument-conformance-passed',matrix,irrational:x.realWitness,rational:k.artifact.issue.argument}));
