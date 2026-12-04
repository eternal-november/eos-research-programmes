import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {deriveRetainedBindings as infer,checkRetainedBindings as replay} from './retained-binding-witness.mjs';
import {proposeConnectedLaw as propose,checkConnectedLaw as checkLaw} from './checked-connected-elaboration.mjs';
import {elaborateConnectedAffine,synthesizeConnectedAffine,installConnectedAffine} from './connected-affine.mjs';
import {compileStochasticConnected,installStochasticConnected} from './stochastic-connected-affine.mjs';
import {buildChecked} from './verify-installed.mjs';
import {synthesizeEpistemicOpenAssembly} from './epistemic-open-synthesis.mjs';
import {mkdtempSync,writeFileSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';

const clone=structuredClone,J=JSON.stringify,C='q';
const digest=v=>createHash('sha256').update(J(v)).digest('hex');
const eq=(terms,equals='0')=>({quantity:C,terms,equals});
const port=(i,p)=>[i,p],slot=(op,role,i,p)=>({sort:'B',at:[op,role,i,p]});
const value=['eq',['field','v','int'],0];
function sources(){
 const world={profile:'exact-rational-boundary/v1',quantities:[C],sorts:{B:{quantity:C,values:[-1,1]},V:{quantity:C,values:[-2,0,2]}},
   cells:{active:'B',decoy:'B',v:'V'},components:{
     probe:{ports:{primary:C,decoy:C,out:C},latent:{ignored:C},laws:[eq({primary:'1',out:'-1'})]},
     settle:{ports:{input:C,bias:C,out:C,ack:C},latent:{},laws:[eq({out:'1',input:'-1',bias:'-1'}),eq({ack:'1'})]},
     plus:{ports:{v:C},latent:{},laws:[eq({v:'1'},'1')]},
     minus:{ports:{v:C},latent:{},laws:[eq({v:'1'},'-1')]}},
   operations:{probe:{instances:{P:'probe'},connect:[],read:{},write:{},
      report:{at:port('P','out'),codes:{'-1':'lo',1:'hi'}},disabled:[],behavior:'functional'}},
   registerBindings:{slots:{
     prompt:slot('probe','read','P','primary'),spare:slot('probe','read','P','decoy'),
     plus:slot('plus','read','S','input'),minus:slot('minus','read','S','input')},
     anchors:{plus:'active',spare:'decoy'},
     equalities:[['prompt','minus'],['minus','plus'],['plus','prompt']]}};
 for(const q of ['plus','minus'])world.operations[q]={instances:{S:'settle',K:q},connect:[{identify:[port('S','bias'),port('K','v')]}],
   read:{},write:{v:port('S','out')},report:{at:port('S','ack'),codes:{0:'ack'}},disabled:[],behavior:'functional'};
 const x=[-1,1].map(active=>({active,decoy:-active,v:0}));
 const packet=(actor,report)=>({actor,report,delay:0}),finished={raw:'ack',alternatives:[[packet('A','end'),packet('B','end')]]};
 const target={actors:[{id:'A',ports:{probe:'port:probe'}},{id:'B',ports:{plus:'port:plus',minus:'port:minus'}}],
   protocol:{start:0,rows:[{grants:{A:1},events:[]},{grants:{B:2},events:[]},{grants:{},events:[]}]},
   delivery:{probe:['lo','hi'].map(raw=>({raw,alternatives:[[packet('A','read'),packet('B',raw),packet('B','read')]]})),
     plus:[finished],minus:[finished]}};
 const support={kind:'connected-affine-open-assembly',world,initial:x.map(x=>({x,delivered:[['start'],['start']]})),
   target,specification:{invariant:true,accept:value,completion:'sure'}};
 const commands=['probe','plus','minus'];
 const weighted={kind:'stochastic-connected-affine',world:clone(world),initial:x.map(x=>({x,g:0,w:'1'})),
   target:{ports:commands.map(op=>({kind:'command',op,address:'port:'+op})),
     delivered:{probe:['lo','hi'].map(raw=>({raw,report:raw,delay:0})),plus:[{raw:'ack',report:'ack',delay:0}],
       minus:[{raw:'ack',report:'ack',delay:0}]}},
   specification:{procedure:{op:'seq',terms:[{op:'act',name:'probe'},{op:'choose',names:['plus','minus']}]},
     accept:true,score:['indicator',value],floors:['2']},
   uncertainty:{authority:'full-state-after-command',persistent:['active','decoy'],
     menus:Object.fromEntries(commands.map(q=>[q,[q]])),lotteries:Object.fromEntries(commands.map(q=>[q,
       {given:[],draws:{},scale:'1',cases:[{when:{},atoms:[{draw:{},mass:'1'}]}]}]))}};
 return {support,weighted};
}

const {support,weighted}=sources(),w=support.world;
const found=infer(w);
assert.equal(found.status,'retained-binding-witness',J(found));
const receipt=found.witness;
const verified=replay(w,receipt);
assert.equal(verified.status,'checked-retained-bindings');
assert.deepEqual(verified.world.operations.probe.read,{active:port('P','primary'),decoy:port('P','decoy')});
assert.deepEqual(verified.world.operations.plus.read,{active:port('S','input')});
assert.deepEqual(verified.world.operations.minus.read,{active:port('S','input')});

// A compiler that substitutes by sort could emit this equally typed port
// binding. Neither of the proposed witness nodes is licensed at that scope.
const wrong=clone(receipt);wrong.nodes.prompt={root:'spare',parent:'spare',edge:0,rank:1,cell:'decoy'};
assert.equal(replay(w,wrong).status,'invalid-retained-binding-witness');
assert.equal(elaborateConnectedAffine(support,{bindingWitness:wrong,maxAlgebra:1}).status,'invalid-retained-binding-witness');
assert.equal(compileStochasticConnected(weighted,{bindingWitness:wrong,maxAlgebra:1}).status,'invalid-retained-binding-witness');
const rankCycle=clone(receipt);
rankCycle.nodes.plus={root:'plus',cell:'active',parent:'prompt',edge:2,rank:2};
assert.equal(replay(w,rankCycle).status,'invalid-retained-binding-witness');

// Every existing local proof step still checks against the revised
// explicit facts. But a non-tree equality in the authored handoff
// forces those two individual answers to agree, and they do not.
const contradiction=clone(w);
contradiction.registerBindings.equalities.push(['prompt','spare']);
const incomplete=clone(receipt);incomplete.source=digest(contradiction);
assert.match(replay(contradiction,incomplete).reason,/dropped an authored equality/);
const counter=infer(contradiction);
assert.equal(counter.status,'retained-binding-conflict');
assert.deepEqual(replay(contradiction,counter.conflict).anchors,counter.anchors);
const forgedCounter=clone(counter.conflict);forgedCounter.path[0].edge=9999;
assert.equal(replay(contradiction,forgedCounter).status,'invalid-retained-binding-witness');

const partial=clone(support);delete partial.world.registerBindings.anchors.plus;
const open=infer(partial.world),pending=replay(partial.world,open.witness);
assert.equal(pending.status,'retained-binding-holes');
assert.deepEqual(pending.holes[0].occurrences.map(o=>o.slot).sort(),['minus','plus','prompt']);
assert.equal(elaborateConnectedAffine(partial,{bindingWitness:open.witness,maxAlgebra:1}).status,'retained-binding-holes');
assert.equal(synthesizeConnectedAffine(partial).status,'retained-binding-holes');
assert.equal(propose(partial).status,'retained-binding-holes');
const oneName=clone(partial.world);
oneName.sorts.Other=clone(oneName.sorts.B);
oneName.cells.decoy='Other';
oneName.registerBindings.slots.spare.sort='Other';
assert.equal(replay(oneName,infer(oneName).witness).status,'retained-binding-holes');
const fresh=clone(partial);
fresh.world.registerBindings.anchors.minus='active';
assert.equal(replay(fresh.world,open.witness).status,'invalid-retained-binding-witness');
assert.equal(synthesizeConnectedAffine(fresh).status,'connected-affine-synthesized');

// The forest is legal but the legacy lowered interface cannot encode
// two distinct pre-state pins of one cell in one operation. This is
// a realization hole, not an assertion that the aliases were false.
const explicitSource=s=>{
 const explicit=clone(s);
 delete explicit.world.registerBindings;
 explicit.world.operations.probe.read={active:port('P','primary'),decoy:port('P','decoy')};
 explicit.world.operations.plus.read={active:port('S','input')};
 explicit.world.operations.minus.read={active:port('S','input')};
 return explicit;
};
const duplicate=clone(w);duplicate.registerBindings.anchors.spare='active';
const goodLocal=infer(duplicate);
assert.equal(goodLocal.status,'retained-binding-witness');
assert.equal(replay(duplicate,goodLocal.witness).status,'retained-binding-layout-unresolved');

for(const s of [support,weighted]){
 const p=propose(s);assert.equal(p.status,'proposed-connected-law',J(p));
 const transported=JSON.parse(J(p.artifact)),law=checkLaw(s,transported);
 assert.equal(law.status,'verified-connected-law',J({status:law.status,reason:law.reason}));
 const e=propose(explicitSource(s));assert.equal(e.status,'proposed-connected-law');
 for(const field of ['worldDescription','initial','specification','target'])
   assert.deepEqual(p.artifact.law[field],e.artifact.law[field]);
 const image=s.kind===support.kind?synthesizeEpistemicOpenAssembly(law.law):buildChecked(law.law);
 assert.ok(image.image,image.reason);
 const forged=clone(transported);
 const model=forged.law.worldDescription;
 if(model.plant)model.plant.modules.Connected.plus.cases[0].outcomes[0].mass='2';
 else model.modules.Connected.plus.cases[0].outcomes[0].patch.v=2;
 assert.equal(checkLaw(s,forged).status,'invalid-connected-law-witness');
 const omitted=clone(transported);delete omitted.bindings.nodes.prompt;
 assert.equal(checkLaw(s,omitted).status,'invalid-retained-binding-witness');
 const misScoped=clone(transported);
 misScoped.bindings.nodes.prompt=movedFromSpare(misScoped.bindings.nodes.spare);
 assert.equal(checkLaw(s,misScoped).status,'invalid-retained-binding-witness');
 const changed=clone(s);changed.world.registerBindings.equalities.reverse();
 assert.equal(checkLaw(changed,transported).status,'invalid-connected-law-witness');
}
function movedFromSpare(n){return {...n,parent:'spare',edge:0,rank:1};}
const supported=synthesizeConnectedAffine(support),weightedResult=compileStochasticConnected(weighted);
assert.equal(supported.status,'connected-affine-synthesized',J(supported));
assert.equal(weightedResult.status,'stochastic-connected-synthesized',J(weightedResult));
assert.deepEqual(weightedResult.value,['2']);
for(const [reading,op] of [['lo','plus'],['hi','minus']]){
 const s=installConnectedAffine(support,supported.image);
 assert.equal(s.initialize([['start'],['start']]).status,'open');
 assert.equal(s.begin('grant','A').address,'port:probe');s.receive([['read'],[reading,'read']]);
 assert.equal(s.begin('grant','B').address,'port:'+op);
 assert.equal(s.receive([['end'],['end']]).status,'done');
 const m=installStochasticConnected(weighted,weightedResult.image);
 assert.equal(m.current().address,'port:probe');
 assert.equal(m.receive([reading]).address,'port:'+op);
 assert.equal(m.receive(['ack']).status,'done');
}

const dir=mkdtempSync(join(tmpdir(),'checked-connected-')), jp=join(dir,'source.json'),ip=join(dir,'image.json');
function cli(args,input){
 const r=spawnSync(process.execPath,[fileURLToPath(new URL('./portable.mjs',import.meta.url)),...args],{input,encoding:'utf8'});
 assert.ok(r.stdout.trim(),r.stderr);
 return {code:r.status,last:r.stdout.trim().split('\n').map(JSON.parse).at(-1)};
}
try{
 for(const s of [support,weighted]){
   writeFileSync(jp,J(s));const b=cli(['compile',jp]);assert.equal(b.code,0,J(b));
   writeFileSync(ip,J(b.last));assert.equal(cli(['check',jp,ip]).code,0);
 }
}finally{rmSync(dir,{recursive:true,force:true});}
console.log(J({status:'checked-connected-elaboration-passed',closedBindings:Object.keys(receipt.nodes).length,
 incomplete:pending.holes.length,wrongAnchor:counter.anchors,weighted:weightedResult.value}));
