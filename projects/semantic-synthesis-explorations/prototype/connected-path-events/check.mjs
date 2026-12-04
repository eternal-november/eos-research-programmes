import assert from 'node:assert/strict';
import {rational,show} from '../rational.mjs';
import {stable} from '../connected-continuous-laws/source.mjs';
import {FORMAT,readPath,qualify} from './source.mjs';
import {compile} from './synthesis.mjs';
import {directFeasibility,verifyOriginal,install,reference} from './original.mjs';
import {roots,held} from './path.mjs';

const ratio=(n,d=1)=>show(rational(BigInt(n),BigInt(d)));
const eq=(quantity,terms,equals='0')=>({quantity,terms,equals});
const quotient=(from,to,factor='1')=>({from,to,factor});
const facet=(terms,bound)=>({terms,bound});
const response=(id,trigger,reply,lo,hi,whilePending=[])=>({id,trigger,response:reply,window:[lo,hi],whilePending});
const atom=(kind,attr={})=>({kind,...attr});
const crossing=direction=>atom('crossing',{event:'Level',direction});
function family(k,wire='pPlus'){
 // The #1533 class of two connected affine components, quantified over k.
 // Integral of y over the first full hold is zero at every supplied k.
 // Reversing the derivative wiring preserves both action endpoints but
 // reverses the interior sign, without adding a sensor or action.
 const A={states:{x:{quantity:'L',rate:'R'}},ports:{p:'R'},private:{relay:'R'},outputs:{},
   held:{u:'R'},disturbances:{},laws:[eq('R',{'dt:x':'1',relay:'-1',u:'-1'}),eq('R',{relay:'1',p:'-1'})]};
 const B={states:{y:{quantity:'L',rate:'R'}},ports:{pPlus:'R',pMinus:'R'},private:{},outputs:{sense:'L'},
   held:{},disturbances:{},laws:[eq('R',{'dt:y':'1'},ratio(-2*k)),
     eq('R',{pPlus:'1',y:quotient('L','R','-1')}),
     eq('R',{pMinus:'1',y:quotient('L','R','1')}),eq('L',{sense:'1',y:'-1'})]};
 const ops=['quiet','cross'];
 const world={scope:'all-differential-states-on-declared-input-hull',components:{A,B},lottery:null,
   connections:[{kind:'identify',ports:['A.p','B.'+wire]}],
   modes:Object.fromEntries(ops.map(op=>[op,{held:{'A.u':op==='quiet'?ratio(-k,2):'0'},disturbances:[{}]}])),
   crossings:[{id:'Level',terms:{'A.x':'1'},bound:ratio(3*k,16)}]};
 const analysis={grid:{'A.x':[-4,-1,1,4].map(i=>ratio(i*k)),
   'B.sense':[-4,-1,0,4].map(i=>ratio(i*k))},precision:{order:4,segments:12}};
 const target={ports:ops.map(op=>({kind:'command',op,address:'apply:'+op})),
    reports:['B.sense'],holds:Object.fromEntries(ops.map(op=>[op,['1','1']]))};
 const specification={procedure:{op:'choose',names:ops},accept:true,score:0,floors:['0'],
    flowSafety:[facet({'A.x':'1'},ratio(2*k))],flowGoal:[facet({'A.x':'-1'},ratio(3*k))],
    temporal:{coordinates:['A.x'],clauses:[
       response('RealRise',atom('issued'),crossing('rise'),'1/4','1/4'),
       response('PhysicalFall',crossing('rise'),crossing('fall'),'1/2','1/2',
         [{a:['-1'],b:ratio(-k,4)}])
    ]}};
 const initial=[{box:{'A.x':['0','0'],'B.y':[ratio(k),ratio(k)]},g:0,w:'1'}];
 return {kind:FORMAT,world,analysis,specification,target,initial};
}
const good=j=>{
 const r=compile(j);assert.equal(r.status,'connected-event-compiled',JSON.stringify(r));
 assert.equal(verifyOriginal(j,r.artifact.image).status,'original-connected-event-verified');
 assert.equal(directFeasibility(j).winning,true);
 return r.artifact;
};
const directHeld=(j,k)=>{const m=qualify(readPath(j),'original');return held(m,roots(m)[0],k,true,()=>{});};
const rows=[];
for(const k of [1,2,5]){
 const j=family(k),reverse=family(k,'pMinus'),a=good(j);
 const first=a.image.rows[a.image.start];
 assert.equal(first.port,'apply:cross');
 assert.deepEqual(Object.keys(first.exits).sort(),['["sample:[0]"]','["sample:[1]"]'],
   'shared quantizer boundary retains both existing native observations');
 for(const op of ['quiet','cross']){
    const p=directHeld(j,op),q=directHeld(reverse,op);
    assert.equal(stable(p.after.x),stable(q.after.x),'same original endpoint under each command');
    assert.deepEqual(p.outcomes.map(z=>z.label),q.outcomes.map(z=>z.label),'same actual target reports');
 }
 const original=reference(j,a,{reportChoices:[1]});
 assert.equal(original.status,'original-connected-event-settled');
 assert.equal(original.commands,1,'no crossing callback or interruption was installed');
 assert.deepEqual(original.trace.map(x=>[x.at,x.kind,x.direction??null]),[
    ['0','issued',null],['1/4','crossing','rise'],['3/4','crossing','fall'],['1','delivered',null]
 ]);
 assert.equal(install(j,a).receive(['sample:[0]'],'3/4').status,'outside-hold-contract');
 const revisedAfterInstall=structuredClone(j),stableMachine=install(revisedAfterInstall,a);
 revisedAfterInstall.target.holds.cross[0]='3/4';
 assert.equal(stableMachine.receive(['sample:[0]'],'3/4').status,'outside-hold-contract',
   'checked receipt is bound to original hold law, not a mutable job array');
 const stale=verifyOriginal(reverse,a.image);
 assert.equal(stale.status,'original-connected-event-rejected');
 assert.equal(stale.witness.rule,'RealRise');
 assert.equal(install(reverse,a).status,'refused-before-dispatch');
 assert.equal(directFeasibility(reverse).winning,false);
 assert.equal(compile(reverse).status,'unrealizable-within-source');

 const tight=structuredClone(j);
 tight.specification.temporal.clauses[1].whilePending[0].b=ratio(-k,5);
 const interior=verifyOriginal(tight,a.image);
 assert.equal(interior.witness.reason,'unsafe-before-response');
 assert.equal(interior.witness.cut,'within-qualified-span');
 assert.equal(directFeasibility(tight).winning,false,'endpoint-only span test would falsely accept');
 assert.equal(compile(tight).status,'unrealizable-within-source');

 const tangent=structuredClone(j);tangent.world.crossings[0].bound=ratio(k,4);
 assert.equal(compile(tangent).status,'unrealizable-within-source');
 assert.equal(directFeasibility(tangent).winning,false);
 const irrational=structuredClone(j);irrational.world.crossings[0].bound=ratio(k,8);
 assert.equal(compile(irrational).status,'unresolved');
 assert.equal(verifyOriginal(irrational,a.image).status,'unqualified-native-crossing-time');
 const edge=structuredClone(j);edge.world.crossings[0].bound='0';
 assert.equal(compile(edge).status,'unresolved');
 assert.equal(verifyOriginal(edge,a.image).status,'unqualified-native-crossing-boundary');
 const tie=structuredClone(j);tie.world.crossings.push({...tie.world.crossings[0],id:'Second'});
 assert.equal(compile(tie).status,'unresolved');
 assert.equal(verifyOriginal(tie,a.image).status,'unqualified-native-crossing-tie');

 const carry=structuredClone(j);
 const [needRise,needFall]=carry.specification.temporal.clauses;
 needRise.trigger=atom('issued',{operation:'cross'});
 carry.specification.temporal.clauses=[needRise,needFall,
    response('CarryAcrossReturn',crossing('fall'),atom('delivered',{operation:'quiet'}),'5/4','5/4')];
 carry.specification.procedure={op:'seq',terms:[{op:'act',name:'cross'},{op:'act',name:'quiet'}]};
 const later=good(carry),future=reference(carry,later);
 assert.equal(future.commands,2);
 assert.deepEqual(future.trace.filter(t=>t.kind==='delivered').map(x=>x.at),['1','2']);
 const early=structuredClone(carry);early.specification.temporal.clauses[2].window=['1','1'];
 assert.equal(verifyOriginal(early,later.image).witness.rule,'CarryAcrossReturn');
 assert.equal(compile(early).status,'unrealizable-within-source');
 rows.push({coefficient:k,port:first.port,reports:Object.keys(first.exits).length,
   originalTimes:original.trace.map(x=>x.at),stale:stale.witness.reason});
}
// A missing timing witness on an unused legal action does not veto a
// checked controller or become proof that the unused action is impossible.
const residual=family(1);
residual.world.modes.quiet.held['A.u']='1/4';
assert.equal(good(residual).image.rows[0].port,'apply:cross');
residual.specification.procedure={op:'act',name:'quiet'};
assert.equal(compile(residual).status,'unresolved');
assert.equal(directFeasibility(residual).status,'direct-original-connected-event-unresolved');
const unknown=family(1);unknown.target.holds.cross=['1','2'];
assert.equal(compile(unknown).status,'unqualified-continuous-event-profile');
console.log(JSON.stringify({status:'connected-path-events-conformance-passed',rows}));
