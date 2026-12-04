import assert from 'node:assert/strict';
import {rational,show} from '../rational.mjs';
import {stateCell} from '../guarded-causal-feedback/source.mjs';
import {FORMAT} from './source.mjs';
import {compileArrangement} from './lowering.mjs';
import {checkArrangement,checkOriginalArrangement,compareOriginalPolicies,runArrangement} from './original.mjs';

const I=x=>['in',x],old=x=>['old',x],not=x=>['not',x],xor=(x,y)=>['xor',x,y];
const eq=(x,y)=>['eq','Bit',x,y],lit=(s,v)=>['lit',s,v],choose=(x,y,z)=>['if',x,y,z];
const type=(sort,term)=>({sort,term}),port=(a,b)=>['port',a,b],wire=(a,b,from)=>({to:[a,b],from});
const text=v=>lit('Mode',v),bool=v=>lit('Bit',v),age=v=>lit('Age',v),gate=v=>lit('Gate',v),report=v=>lit('Label',v);
const direct=(n,d=1n)=>show(rational(n,d));
function family(d,k,{late=false,rough=false,hot=false,tight=false,sourceLayout='Base'}={}){
 const equals=v=>eq(I('kind'),text(v)),insert=Object.fromEntries(['probe','freeze','shake','hot','cool','low','high'].map(v=>[v,{action:v}]));
 const refresh=choose(equals('probe'),bool(true),equals('shake'));
 const isEnd=choose(equals('low'),bool(true),equals('high'));
 const advance=Array.from({length:5},(_,i)=>i).reduceRight((v,i)=>choose(eq(old('debt'),age(i)),age(i+1),v),age(5));
 const allowed=choose(eq(I('gate'),gate('any')),bool(true),eq(equals('high'),eq(I('gate'),gate('onlyHigh'))));
 const atoms=[false,true].flatMap(n=>[false,true].map(m=>({values:{n,m},mass:String(n===m?k:1)})));
 const L=['Base','Tune','Prime'],steps=Array(d).fill('freeze');
 if(rough)steps[0]='shake';
 if(hot){steps[0]='hot';steps[1]='cool';}
 const actions={
   p:{from:L,to:null,ticks:['probe'],charge:0},
   stay:{from:L,to:null,ticks:['freeze'],charge:0},
   tune:{from:['Base'],to:'Tune',ticks:steps,charge:3},
   premium:{from:['Base'],to:'Prime',ticks:['shake'],charge:1},
   low:{from:L,to:null,ticks:['low'],charge:0},
   high:{from:L,to:null,ticks:['high'],charge:0}
 };
 return {kind:FORMAT,network:{clock:'one-tick-per-authorized-command',sorts:{Bit:[false,true],Age:[0,1,2,3,4,5],Label:['lo','hi'],
      Gate:['onlyLow','onlyHigh','any'],Mode:Object.keys(insert)},
   commandInputs:{action:'Mode'},commands:insert,draw:{scope:'fresh-joint-per-native-tick',fields:{n:'Bit',m:'Bit'},atoms},
   components:{
    A:{states:{bias:'Bit'},inputs:{stored:'Bit',effect:'Bit',kind:'Mode'},outputs:{
       hint:type('Bit',old('bias')),
       advance:type('Bit',choose(refresh,xor(xor(old('bias'),I('stored')),I('effect')),I('stored')))},next:{bias:old('bias')}},
    B:{states:{success:'Bit',debt:'Age',owing:'Bit'},
       inputs:{mem:'Bit',hint:'Bit',sense:'Bit',gate:'Gate',kind:'Mode'},outputs:{
       relay:type('Bit',I('mem')),
       low:type('Gate',gate('onlyLow')),high:type('Gate',gate('onlyHigh')),both:type('Gate',gate('any')),
       readout:type('Label',choose(xor(xor(I('mem'),I('hint')),I('sense')),report('hi'),report('lo')))},
       next:{success:choose(isEnd,choose(allowed,eq(equals('high'),I('mem')),bool(false)),bool(false)),
          owing:choose(isEnd,bool(false),choose(equals('probe'),bool(true),old('owing'))),
          debt:choose(isEnd,age(0),choose(equals('probe'),age(0),choose(equals('cool'),age(0),
             choose(equals('hot'),age(5),choose(old('owing'),advance,age(0))))))}}
   },wires:[wire('A','stored',port('B','relay')),wire('A','effect',['draw','n']),wire('A','kind',['command','action']),
      wire('B','mem',['delay','lag']),wire('B','hint',port('A','hint')),wire('B','sense',['draw','m']),
      wire('B','gate',port('B','low')),wire('B','kind',['command','action'])],
   registers:[{id:'lag',sort:'Bit',source:port('A','advance')}],report:port('B','readout')},
   layouts:{Base:{rewire:[]},Tune:{rewire:[wire('B','gate',port('B','high'))]},
      Prime:{rewire:[wire('B','gate',port('B','both')),wire('B','sense',['draw','n'])]}},
   initial:[false,true].map(b=>({layout:sourceLayout,remaining:tight?2:5,
     local:{A:{bias:b},B:{success:false,debt:0,owing:false}},registers:{lag:b},weight:'8',g:0})),
   native:{horizon:d+2,actions},
   specification:{procedure:{op:'seq',terms:[{op:'act',name:'p'},{op:'choose',names:['stay','tune','premium']},
         {op:'choose',names:['low','high']}]},
      invariant:['le',['field',stateCell('B','debt'),'int'],d],
      accept:['not',['field',stateCell('B','owing'),'bool']],
      score:['indicator',['field',stateCell('B','success'),'bool']],floors:['12']},
   target:{ports:Object.keys(actions).map(op=>({kind:'command',op,address:'native:'+op})),
      delivered:Object.fromEntries(Object.keys(actions).map(a=>[a,['lo','hi'].map(raw=>({
         raw,report:a==='p'?raw:null,after:a==='p'&&late?1:0}))]))}};
}
function good(j){
 const r=compileArrangement(j);assert.equal(r.status,'arrangement-compiled',JSON.stringify(r).slice(0,1600));
 assert.equal(checkArrangement(j,r.artifact).status,'original-arrangement-verified');return r;
}
const fixtures=[];
for(const [d,k] of [[2,4],[2,9],[3,15]]){
 const j=family(d,k),r=good(j),v=direct(16n*BigInt(k),BigInt(k+1));
 const plan=r.artifact.program,probe=plan.rows[plan.start];
 assert.equal(probe.port,'native:p');
 assert.equal(plan.rows[probe.exits['["lo"]']].port,'native:stay');
 assert.equal(plan.rows[probe.exits['["hi"]']].port,'native:tune');
 assert.deepEqual(r.value,[v]);
 const comparison=compareOriginalPolicies(j,{uniformAt:1});
 assert.equal(comparison.adaptive,v);assert.deepEqual(comparison.uniform,{stay:'8',tune:'8',premium:'8'});
 const unrealStart=family(d,k,{sourceLayout:'Prime'});
 // This comparator is retained as the tempting fixed-layout number, NOT
 // used as an admissible start or a baseline over the declared initial law.
 assert.equal(compareOriginalPolicies(unrealStart).adaptive,'16');
 const run=runArrangement(j,r.artifact,{choices:[0,3,0,0]});
 assert.equal(run.status,'original-arrangement-settled');
 assert.equal(run.x.layout,'Tune');
 assert.equal(run.x.remaining,2);
 assert.equal(run.x.time,d+2);
 assert.equal(run.trace.filter(e=>e.kind==='issued').length,3,'no synthetic internal controller grant');
 const edge=run.trace.find(e=>e.kind==='physical-rewire-commit');
 assert.equal(edge.time,d+1);assert.equal(edge.from,'Base');assert.equal(edge.to,'Tune');
 const stale=family(d,k,{rough:true}),old=checkOriginalArrangement(stale,plan);
 assert.equal(old.status,'original-arrangement-floor-missed',JSON.stringify(old));
 assert.deepEqual(old.value,[direct(8n*BigInt(k)+4n*BigInt(k+1),BigInt(k+1))]);
 assert.equal(runArrangement(stale,r.artifact).status,'refused-before-native-arrangement-dispatch');
 const heat=family(d,k,{hot:true}),witness=checkOriginalArrangement(heat,plan);
 assert.equal(witness.status,'original-arrangement-rejected',JSON.stringify(witness));
 assert.match(witness.reason,/inside/);
 assert.equal(witness.trace.at(-1).operation,'hot');
 assert.equal(compileArrangement(heat).status,'unrealizable-within-source');
 const late=family(d,k,{late:true});
 assert.equal(compileArrangement(late).status,'unrealizable-within-source');
 assert.equal(compareOriginalPolicies(late).adaptive,'8');
 const lateWithWeaker=structuredClone(late);
 lateWithWeaker.specification.floors=['8'];
 // This separate authored forced-move query checks a report that
 // matures inside transit but is delivered only after actual commit.
 lateWithWeaker.specification.procedure.terms[1]={op:'act',name:'tune'};
 const lateRun=runArrangement(lateWithWeaker,good(lateWithWeaker).artifact);
 const callbacks=lateRun.trace.filter(e=>e.kind==='actual-callback');
 assert.equal(callbacks[0].time,1);assert.equal(callbacks[0].view.length,0);
 assert.equal(callbacks[1].time,d+1);
 assert.equal(callbacks[1].view.length,1,'a pending authored report survives paid motion until the rewire callback');
 assert.equal(lateRun.trace.find(e=>e.kind==='physical-rewire-commit').time,callbacks[1].time);
 assert.equal(compileArrangement(family(d,k,{tight:true})).status,'unrealizable-within-source');
 const closed=checkOriginalArrangement(family(d,k,{tight:true}),plan);
 assert.match(closed.reason,/cost/);
 fixtures.push({motionTicks:d,coupling:k+'/'+(k+1),adaptive:v,static:comparison.uniform,
   preinstalledPrime:'16',actualPrime:'8',roughStale:old.value[0],complete:r.terminals});
}
const wrong=family(2,4);wrong.layouts.Tune.rewire[0].from=port('B','readout');
assert.equal(compileArrangement(wrong).status,'invalid-feedback-source');
const noHorizon=family(2,4);noHorizon.native.horizon=65;
assert.equal(compileArrangement(noHorizon).status,'arrangement-analysis-unresolved');
assert.equal(compileArrangement(family(2,4),{checkBudget:1}).status,'arrangement-candidate-not-certified');

const event=(kind,...pairs)=>({kind,...Object.fromEntries(pairs)});
const onMove=event('physical-tick',['action','tune'],['operation','freeze']);
const ready=event('deliver'),switched=event('physical-rewire-commit',['action','tune']);
const response=(id,trigger,reaction,min,max,whilePending=[])=>({id,trigger,response:reaction,
   window:[String(min),String(max)],whilePending});
let timed=0;
for(const d of [2,3]){
 // Keep all original guarded and motion laws. A report matures during the
 // move but isn't delivered until its one existing post-commit callback.
 const j=family(d,4,{late:true}),s=j.specification;
 s.floors=['8'];s.procedure.terms[1]={op:'act',name:'tune'};
 s.temporal={coordinates:[],clauses:[
    response('EveryInteriorTick',onMove,ready,0,d-1),
    response('CarryFromPriorCommand',event('physical-tick',['action','p']),ready,d,d),
    response('AfterCommit',switched,ready,0,0)
 ]};
 const complete=good(j),p=complete.artifact.program;
 assert.equal(compareOriginalPolicies(j).adaptive,complete.value[0]);
 const r=runArrangement(j,complete.artifact);
 assert.equal(r.trace.filter(e=>e.kind==='issued').length,s.procedure.terms.length);
 assert.deepEqual(r.trace.filter(e=>e.kind==='actual-callback').map(e=>e.view.length),[0,1,0]);
 assert.equal(r.trace.find(e=>e.kind==='physical-rewire-commit').time,d+1);
 const faster=structuredClone(j);
 // Removing interior triggers or pretending maturity is delivery both
 // wrongly accept this old executable at an insufficient deadline.
 faster.specification.temporal.clauses[0].window[1]=String(d-2);
 assert.equal(compileArrangement(faster).status,'unrealizable-within-source');
 assert.equal(compareOriginalPolicies(faster).adaptive,null);
 const rejected=checkOriginalArrangement(faster,p);
 assert.equal(rejected.witness.rule,'EveryInteriorTick');
 assert.equal(rejected.witness.since,'2');
 assert.equal(rejected.witness.reason,'response-window-closed');
 assert.equal(runArrangement(faster,complete.artifact).status,'refused-before-native-arrangement-dispatch');
 const spanning=structuredClone(j);
 spanning.specification.temporal.clauses[1].window=[String(d-1),String(d-1)];
 const expired=checkOriginalArrangement(spanning,p);
 assert.equal(expired.witness.rule,'CarryFromPriorCommand');
 assert.equal(expired.witness.since,'1');
 assert.equal(compileArrangement(spanning).status,'unrealizable-within-source');
 const reversed=structuredClone(j);
 reversed.specification.temporal.clauses[2]=response('WrongOrder',ready,switched,0,0);
 assert.equal(checkOriginalArrangement(reversed,p).witness.rule,'WrongOrder');
 assert.equal(compareOriginalPolicies(reversed).adaptive,null);
 const stillPending=structuredClone(j);
 stillPending.specification.temporal.clauses.push(response('MustNotReset',
    event('charged'),event('charged',['action','p']),0,30));
 const strict=checkOriginalArrangement(stillPending,p);
 assert.equal(strict.witness.reason,'settled-with-undischarged-obligation');
 assert.equal(compareOriginalPolicies(stillPending).adaptive,null);
 const invalid=structuredClone(j);invalid.specification.temporal.clauses[1].window=[0,1];
 assert.equal(compileArrangement(invalid).status,'invalid-arrangement-source');
 const sparse=structuredClone(j),slot=Array(1);slot.fake={a:[],b:'0'};
 sparse.specification.temporal.clauses[1].whilePending=slot;
 assert.equal(compileArrangement(sparse).status,'invalid-arrangement-source');
 ++timed;

 // By changing only an authored joint requirement in the existing family,
 // choose a different already-granted move. The simple original comparator
 // uses complete traces and independently reflects the same value.
 const choice=family(d,4),old=good(choice);
 choice.specification.floors=['8'];
 choice.specification.temporal={coordinates:[],clauses:[
    response('CommitInOne',event('physical-tick',['action','p']),
      event('physical-rewire-commit'),1,1)
 ]};
 const moved=good(choice),rows=moved.artifact.program.rows;
 assert.equal(rows[rows[moved.artifact.program.start].exits['["hi"]']].port,'native:premium');
 assert.equal(rows[rows[moved.artifact.program.start].exits['["lo"]']].port,'native:premium');
 assert.equal(compareOriginalPolicies(choice).adaptive,moved.value[0]);
 assert.equal(checkOriginalArrangement(choice,old.artifact.program).witness.rule,'CommitInOne');
 ++timed;

 const hot=family(d,4,{late:true,hot:true});
 hot.specification.floors=['8'];
 hot.specification.procedure.terms[1]={op:'act',name:'tune'};
 delete hot.specification.invariant;
 const previously=good(hot);
 hot.specification.temporal={coordinates:[stateCell('B','debt')],clauses:[
    response('KeepLeaseWhilePending',event('charged',['action','tune']),switched,0,d,
      [{a:['-1'],b:String(-d)}])
 ]};
 const broken=checkOriginalArrangement(hot,previously.artifact.program);
 assert.equal(broken.witness.reason,'unsafe-before-response');
 assert.equal(broken.witness.at,'2');
 assert.equal(broken.witness.cut,'after-primitive');
 assert.equal(compareOriginalPolicies(hot).adaptive,null);
 assert.equal(compileArrangement(hot).status,'unrealizable-within-source');
 ++timed;
}

console.log(JSON.stringify({timed,timedRoute:'one shared fold plus independent original tape',status:'authorized-reconfiguration-conformance-passed',fixtures}));
