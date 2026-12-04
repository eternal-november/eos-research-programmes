import assert from 'node:assert/strict';
import {digest,deriveTheoryReduct,checkTheoryReduct,composeTheoryChain,synthesizeThroughTheory,checkTransportedController,installTransportedController} from './transport.mjs';
import {synthesizeRationalFeedback} from '../rational-feedback-synthesis.mjs';
import {proveRationalReduct,checkRationalReduct} from './rational-reduct.mjs';
import {proveStochasticReduct,checkStochasticReduct} from './stochastic-reduct.mjs';
import {buildChecked,checkProposedImage} from '../verify-installed.mjs';
const printable=x=>JSON.stringify(x,(_,v)=>typeof v==='bigint'?String(v):v);
const row=(coef,bound=0,strict=false)=>({coef:coef.map(String),bound:String(bound),strict});
const eq=c=>[row(c),row(c.map(v=>-v))];
function rationalFamily(k,e){
 // Arbitrary continuous rational retained and discarded coordinates. Not a
 // sampled finite model. The discarded coordinates evolve and are coupled.
 return {kind:'rational-feedback',world:{state:3,
 initial:[[row([1,0,0,-1],e),row([-1,0,0,1],e),row([0,0,0,1],3),row([0,0,0,-1],3)]],
 steps:[[[...eq([-1,0,0,k,1,0,0,0]),...eq([0,-1,0,0,0,1,0,0]),...eq([0,1,-1,0,0,0,1,0]),...eq([0,0,0,0,1,0,0,-1])]]]},
 target:{report:1,argument:1,addresses:['native/parameter'],allowed:[[[]]]},
 specification:{safe:[[[row([0,0,0,0,1,0,0,0],e),row([0,0,0,0,-1,0,0,0],e)]]],goal:[[row([1,0,0],e),row([-1,0,0],e)]]}};
}
function finiteFamily(d){
 const kernel=yes=>({read:{z:'B',h:'B'},write:{win:'B',z:'B',h:'B'},scale:String(d),cases:[false,true].flatMap(z=>[false,true].map(h=>({when:{z,h},outcomes:[{label:'ack',patch:{win:true,z:!h,h:z},mass:String(yes)},{label:'ack',patch:{win:false,z:!h,h:z},mass:String(d-yes)}]})))});
 const plant={semantics:'weighted',sorts:{B:[false,true]},cells:{win:'B',z:'B',h:'B'},modules:{M:{a:kernel(1),b:kernel(d-1)}},bind:{M:{win:'win',z:'z',h:'h'}},sync:{a:{with:[['M','a']],report:'M'},b:{with:[['M','b']],report:'M'}}};
 return {semantics:'weighted',interpretation:'exact',worldDescription:{kind:'stochastic-authority',authority:'full-state-after-command',plant,menus:{low:['a'],high:['b']}},
 specification:{procedure:{op:'choose',names:['low','high']},accept:true,score:['indicator',['field','win','bool']],floors:[String(d-1)]},
 target:{ports:['low','high'].map(op=>({kind:'command',op,address:'native/'+op})),delivered:{low:[{raw:'ack',report:'arrived',delay:0}],high:[{raw:'ack',report:'arrived',delay:0}]}},
 initial:[{x:{win:false,z:false,h:true},g:0,w:BigInt(d)}],premises:{initial:'authored',mission:'authored','world:low':'authored','world:high':'authored','target:low':'authored','target:high':'authored'}};
}
assert.notEqual(digest(1n),digest('1'));assert.throws(()=>digest(new Map()));assert.throws(()=>digest(Array(1)));
let chains=0;
for(const k of [1,2,5])for(const e of [0,1]){
 const source=rationalFamily(k,e),first=deriveTheoryReduct(source,[0,1]);
 assert.equal(first.status,'derived-theory-edge',printable(first));
 const second=deriveTheoryReduct(first.artifact.presentation,[0]);assert.equal(second.status,'derived-theory-edge',printable(second));
 const direct=deriveTheoryReduct(source,[0]).artifact.presentation;
 const coherence=proveRationalReduct(direct,second.artifact.presentation,[0]);assert.equal(checkRationalReduct(direct,second.artifact.presentation,[0],coherence).status,'checked-theory-edge');
 const reverse=proveRationalReduct(second.artifact.presentation,direct,[0]);assert.equal(checkRationalReduct(second.artifact.presentation,direct,[0],reverse).status,'checked-theory-edge');
 const edges=[first.artifact,second.artifact],chain=composeTheoryChain(source,edges);assert.equal(chain.status,'checked-theory-chain');assert.deepEqual(chain.retained,[0]);
 const made=synthesizeThroughTheory(source,edges);assert.equal(made.status,'emitted-transported-controller',printable(made));
 assert.equal(checkTransportedController(source,made.artifact).status,'checked-transported-controller');
 const stream=installTransportedController(source,made.artifact);assert.deepEqual(stream.receive(['1/2']).argument,['1/'+(2*k)]);assert.equal(stream.receive(['0']).status,'done');
 const wrong=structuredClone(first.artifact);wrong.manifest.lawConstructor='finite-support/v1';assert.equal(checkTheoryReduct(source,wrong).status,'rejected-theory-edge');
 const changed=structuredClone(source);changed.world.steps[0][0].push(row([0,0,1,0,0,0,0,0],0));
 const disabled=deriveTheoryReduct(changed,[0,1]);assert.equal(disabled.status,'transport-residual');assert.equal(disabled.requires,'native-enablement-reflection:0');
 const dishonest=structuredClone(first.artifact);dishonest.presentation.specification.goal=[[row([1,0],e+1),row([-1,0],e+1)]];dishonest.manifest.target=digest(dishonest.presentation);
 assert.equal(checkTheoryReduct(source,dishonest).status,'rejected-theory-edge');
 const stale=structuredClone(made.artifact);stale.edges.reverse();assert.equal(checkTransportedController(source,stale).status,'rejected-transported-controller');chains++;
}
for(const d of [5,7,11]){
 const source=finiteFamily(d),first=deriveTheoryReduct(source,['win','z']);assert.equal(first.status,'derived-theory-edge',printable(first));
 const second=deriveTheoryReduct(first.artifact.presentation,['win']);assert.equal(second.status,'derived-theory-edge',printable(second));
 const direct=deriveTheoryReduct(source,['win']).artifact.presentation;
 for(const [a,b] of [[direct,second.artifact.presentation],[second.artifact.presentation,direct]])assert.equal(checkStochasticReduct(a,b,['win'],proveStochasticReduct(a,b,['win'])).status,'checked-theory-edge');
 const made=synthesizeThroughTheory(source,[first.artifact,second.artifact]);assert.equal(made.status,'emitted-transported-controller',printable(made));
 assert.deepEqual(made.artifact.native.claimed,[String(d-1)]);
 const stream=installTransportedController(source,made.artifact);assert.equal(stream.current().address,'native/high');assert.equal(stream.receive(['arrived']).status,'done');
 const same=composeTheoryChain(source,[first.artifact,second.artifact]);assert.deepEqual(same.retained,['win']);
 const wrong=structuredClone(first.artifact);wrong.proof.entries.pop();assert.equal(checkTheoryReduct(source,wrong).status,'rejected-theory-edge');
 const altered=structuredClone(first.artifact);const op=Object.values(altered.presentation.worldDescription.plant.modules.Reduct)[0];op.cases[0].outcomes[0].mass='0';op.cases[0].outcomes[1].mass=String(d);altered.manifest.target=digest(altered.presentation);assert.equal(checkTheoryReduct(source,altered).status,'rejected-theory-edge');
 assert.equal(deriveTheoryReduct(source,['z','h']).status,'transport-residual');
 const timing=structuredClone(first.artifact);timing.presentation.target.delivered.high[0].delay=1;timing.manifest.target=digest(timing.presentation);timing.manifest.interfaceMap.target=digest(timing.presentation.target);assert.equal(checkTheoryReduct(source,timing).status,'rejected-theory-edge');chains++;
}
// A retained-state law may be too coarse even though command/report syntax
// is unchanged. The result is explicitly not native nonexistence.
{
 const source=rationalFamily(1,0);source.world.initial[0].push(...eq([0,1,0,0]));
 source.world.steps[0][0]=[...eq([-1,1,0,1,1,0,0,0]),...eq([0,-1,0,0,0,1,0,0]),...eq([0,1,-1,0,0,0,1,0]),...eq([0,0,0,0,1,0,0,-1])];
 assert.equal(synthesizeRationalFeedback(source).status,'emitted-rational-controller');
 const reduct=deriveTheoryReduct(source,[0]);assert.equal(reduct.status,'derived-theory-edge');
 const failed=synthesizeThroughTheory(source,[reduct.artifact]);assert.equal(failed.status,'unresolved-after-theory-transport');assert.equal(failed.nativeNonexistence,false);
}

// Nontrailing, multicut projection: phases keep real-valued report history.
for(const horizon of [2,3]){
 const source=rationalFamily(3,0),step=source.world.steps[0],safe=source.specification.safe[0];
 source.world.steps=Array.from({length:horizon},()=>structuredClone(step));
 source.specification.safe=Array.from({length:horizon},()=>structuredClone(safe));
 source.target.addresses=Array.from({length:horizon},(_,i)=>'native/phase'+i);
 source.target.allowed=Array.from({length:horizon},()=>[[]]);
 const a=deriveTheoryReduct(source,[2,0]),b=deriveTheoryReduct(a.artifact.presentation,[1]);
 assert.equal(b.status,'derived-theory-edge',printable(b));
 const made=synthesizeThroughTheory(source,[a.artifact,b.artifact]);assert.equal(made.status,'emitted-transported-controller',printable(made));
 const stream=installTransportedController(source,made.artifact);assert.deepEqual(stream.receive(['1/2']).argument,['1/6']);
 for(let i=1;i<horizon;i++)assert.deepEqual(stream.receive(['0']).argument,['0']);
 assert.equal(stream.receive(['0']).status,'done');chains++;
}
// Adaptive stochastic class: the report and retained bit are one joint
// outcome. Later numeric floors depend on a command selected from that
// report, not merely on choosing the largest one-step reward.
for(const d of [5,7]){
 const source=finiteFamily(d),plant=source.worldDescription.plant;plant.cells.bit='B';plant.bind.M.bit='bit';
 const probe={read:{z:'B',h:'B'},write:{bit:'B',z:'B',h:'B'},scale:String(d),cases:[false,true].flatMap(z=>[false,true].map(h=>({when:{z,h},outcomes:[
 {label:'zero',patch:{bit:false,z:!h,h:z},mass:'1'},{label:'one',patch:{bit:true,z:!h,h:z},mass:String(d-1)}]})))};
 const settle=want=>({read:{bit:'B'},write:{win:'B'},scale:String(d),cases:[false,true].map(bit=>({when:{bit},outcomes:[{label:'ack',patch:{win:true},mass:String(bit===want?d-2:0)},{label:'ack',patch:{win:false},mass:String(bit===want?2:d)}]}))});
 plant.modules.M={probe,zero:settle(false),one:settle(true)};plant.sync=Object.fromEntries(['probe','zero','one'].map(op=>[op,{with:[['M',op]],report:'M'}]));
 source.worldDescription.menus={probe:['probe'],zero:['zero'],one:['one']};source.initial[0].x.bit=false;source.initial[0].w=BigInt(d*d);
 source.specification.procedure={op:'seq',terms:[{op:'act',name:'probe'},{op:'choose',names:['zero','one']}]};source.specification.floors=[String(d*(d-2))];
 source.target={ports:['probe','zero','one'].map(op=>({kind:'command',op,address:'native/'+op})),delivered:{probe:[{raw:'zero',report:'zero',delay:0},{raw:'one',report:'one',delay:0}],zero:[{raw:'ack',report:'arrived',delay:0}],one:[{raw:'ack',report:'arrived',delay:0}]}};
 source.premises={initial:'authored',mission:'authored',...Object.fromEntries(['probe','zero','one'].flatMap(op=>[['world:'+op,'law'],['target:'+op,'interface']]))};
 const a=deriveTheoryReduct(source,['bit','win','z']),b=deriveTheoryReduct(a.artifact.presentation,['bit','win']);
 assert.equal(b.status,'derived-theory-edge',printable(b));const made=synthesizeThroughTheory(source,[a.artifact,b.artifact]);assert.equal(made.status,'emitted-transported-controller',printable(made));
 assert.deepEqual(made.artifact.native.claimed,[String(d*(d-2))]);
 for(const bit of ['zero','one']){const stream=installTransportedController(source,made.artifact);assert.equal(stream.current().address,'native/probe');assert.equal(stream.receive([bit]).address,'native/'+bit);assert.equal(stream.receive(['arrived']).status,'done');}chains++;
}

// Sound conservative transport need not preserve all native-realizable policies.
for(const d of [5,7]){
 const source=finiteFamily(d),m=source.worldDescription.plant.modules.M;
 for(const c of m.a.cases){c.outcomes[0].mass=String(d-2);c.outcomes[1].mass='2';}
 for(const c of m.b.cases)if(c.when.z){c.outcomes[0].mass='1';c.outcomes[1].mass=String(d-1);}
 source.specification.floors=[String(d-2)];
 const stricter=structuredClone(source);stricter.specification.floors=[String(d-1)];
 const high=buildChecked(stricter);assert.equal(high.status,'emitted');assert.equal(high.image.rows[0].port,'native/high');
 assert.equal(checkProposedImage(source,high.image).status,'emitted');
 const r=deriveTheoryReduct(source,['win']);assert.equal(r.status,'derived-theory-edge',printable(r));assert.equal(r.artifact.proof.exactLawFibres,false);
 assert.notEqual(checkProposedImage(r.artifact.presentation,high.image).status,'emitted');
 const made=synthesizeThroughTheory(source,[r.artifact]);assert.equal(made.status,'emitted-transported-controller',printable(made));assert.equal(made.artifact.native.image.rows[0].port,'native/low');assert.deepEqual(made.artifact.native.claimed,[String(d-2)]);chains++;
}
console.log(JSON.stringify({status:'passed',nativeTransportChains:chains,mechanisms:['symbolic-rational-feedback','exact-adversarial-expectation'],claims:'positive transport, native execution, scoped rejections; no negative reflection'}));
