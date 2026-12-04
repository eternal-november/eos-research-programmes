import assert from 'node:assert/strict';
import {rational as Q,show} from '../rational.mjs';
import {KIND,stable} from './source.mjs';
import {checkConnected,checkConnectedOriginal,checkFirstHoldObstruction,compileConnected,componentCapabilities,
  installConnected,interpretConnected} from './realization.mjs';

// A structural family of law presentations. For the noiseless subclass
// y(t)=y(0)-2kt, and the unchanged wiring for a held mode gives
// x(t)=x(0)+(y(0)+(wire-drive)k)t-kt^2. Tests use exact chart and trajectory
// consequences, not empirical reference trajectories or a chosen scenario.
const frac=(n,d=1)=>show(Q(BigInt(n),BigInt(d)));
const value=k=>frac(k);
const c=(from,to,factor='1')=>({from,to,factor});
const eq=(quantity,terms,equals='0')=>({quantity,terms,equals});
const fac=(terms,bound)=>({terms,bound});
function family(k,{wire=0,weighted=false,disturbance=false,balance=false}={}){
 const A={states:{x:{quantity:'L',rate:'R'}},ports:{p:'R'},private:{relay:'R',spare:'L',paired:'L'},
    outputs:{ghost:'L',driveView:'L'},held:{u:'R'},disturbances:{},
    laws:[eq('R',{'dt:x':'1',relay:'-1',u:'1'}),eq('R',{relay:'1',p:'-1'}),
       eq('L',{spare:'1',paired:'1'}),eq('L',{ghost:'1',spare:'-1'}),
       eq('L',{driveView:'1',u:c('R','L','-1')})]};
 const B={states:{y:{quantity:'L',rate:'R'}},ports:{p0:'R',p1:'R',p2:'R'},private:{free:'R'},
   outputs:{sense:'L'},held:{},disturbances:disturbance?{w:'R'}:{},
   laws:[eq('R',{'dt:y':'1',...(disturbance?{w:'-1'}:{})},value(-2*k)),
     ...[0,1,2].map(j=>eq('R',{['p'+j]:'1',y:c('L','R','-1'),...(disturbance?{w:'-1'}:{})},value(j*k))),
     eq('L',{sense:'1',y:'-1'},'1')]};
 const target={ports:['one','two'].map(op=>({kind:'command',op,address:'apply:'+op})),
   reports:['B.sense'],holds:{one:['1','1'],two:['1','1']}};
 const world={scope:'all-differential-states-on-declared-input-hull',components:{A,B},
   connections:[balance?{kind:'balance',ports:[{at:'A.p',sign:1},{at:'B.p'+wire,sign:-1}]}:
      {kind:'identify',ports:['A.p','B.p'+wire]}],
   modes:Object.fromEntries(['one','two'].map((name,i)=>[name,{held:{'A.u':value((i+1)*k)},
       disturbances:disturbance?[-1,1].map(j=>({'B.w':frac(j*k,128)})):[{}]}])),
   lottery:null};
 const specification={procedure:{op:'choose',names:['one','two']},accept:true,
   score:0,floors:['0'],flowSafety:[fac({'A.x':'1'},frac(k,8))],
   flowGoal:[fac({'A.x':'1'},frac(-3*k,4)),fac({'A.x':'-1'},frac(5*k,4))]};
 const analysis={grid:{'A.x':[-4*k,-2*k].map(value).concat([frac(-5*k,4),frac(-3*k,4),frac(-k,2),'0',frac(k,64),frac(k,8),frac(k,4),value(4*k)]),
   'B.sense':[value(1-4*k),value(1-2*k),value(1-k),frac(20-19*k,20),value(1+k),frac(20+21*k,20),value(1+3*k)]},
   precision:{order:4,segments:96}};
 const initial=[{box:{'A.x':['0',frac(k,64)],'B.y':[value(k),frac(21*k,20)]},g:0,w:'1'}];
 if(weighted){
    const one={read:{},write:{ok:'B'},scale:'4',cases:[{when:{},outcomes:[
       {label:'favored',patch:{ok:true},mass:'3'},{label:'other',patch:{ok:true},mass:'1'}]}]};
    const two={read:{},write:{ok:'B'},scale:'4',cases:[{when:{},outcomes:[
       {label:'favored',patch:{ok:true},mass:'3'},{label:'other',patch:{ok:true},mass:'1'}]}]};
    const cells={ok:'B'},modules={M:{wide:one,fixed:two}};
    const plant={semantics:'weighted',sorts:{B:[false,true]},cells,modules,bind:{M:{ok:'ok'}},
       sync:{wide:{with:[['M','wide']],report:'M'},fixed:{with:[['M','fixed']],report:'M'}}};
    world.lottery={authority:'lottery-after-command-then-adversarial-hold',plant,menus:{wide:['wide'],fixed:['fixed']},
      branchModes:{wide:{favored:'one',other:'two'},fixed:{favored:'two',other:'two'}}};
    delete specification.score;
    specification.floors=['3/4'];specification.service=['field','ok','bool'];
    specification.procedure.names=['wide','fixed'];
    target.ports=['wide','fixed'].map(op=>({kind:'command',op,address:'apply:'+op}));
    target.delivered=Object.fromEntries(target.ports.map(p=>[p.op,[
       {raw:'favored',report:'jointFavored',delay:0},{raw:'other',report:'jointOther',delay:0}
    ]]));
    initial[0].x={ok:false};
 }
 return {kind:KIND,world,analysis,specification,target,initial};
}
const sub=(j,a)=>interpretConnected(j,a);
function ok(j,cap){
 const r=compileConnected(j,cap?{capabilities:cap}:{});
 assert.equal(r.status,'connected-continuous-compiled',JSON.stringify(r).slice(0,1500));
 assert.equal(checkConnected(j,r.artifact).status,'connected-original-verified');
 return r;
}
const metrics=[];
for(const k of [1,2,3]){
 const j=family(k), redo=family(k,{wire:1,balance:k%2===0}),p=componentCapabilities(j.world.components);
 assert.equal(p.status,'local-projection-proposals');
 const q=p.capabilities;
 const first=ok(j,q),second=ok(redo,q);
 assert.deepEqual(first.proof.chart,['B.sense','A.x']);
 assert.equal(first.artifact.image.rows[first.artifact.image.start].port,'apply:one');
 assert.equal(second.artifact.image.rows[second.artifact.image.start].port,'apply:two');
 assert.equal(checkConnectedOriginal(redo,first.artifact.image).status,'connected-original-not-certified');
 const stale=installConnected(redo,first.artifact);assert.equal(stale.status,'refused-before-dispatch');
 const screen=sub(j,{method:'component',capabilities:q}), ref=sub(j,{method:'original'});
 assert.equal(screen.status,'checked-connected-execution');
 assert.deepEqual(screen,ref);
 assert.deepEqual(ref.job.worldDescription.modes.one.matrix,[['0','0'],['1','0']]);
 assert.deepEqual(ref.job.worldDescription.modes.one.drift,[value(-2*k),value(-1-k)]);
 const opposite=sub(redo,{method:'component',capabilities:q});
 assert.deepEqual(opposite.job.worldDescription.modes.one.drift,[value(-2*k),'-1']);
 assert.equal(stable(screen.proof),stable(opposite.proof));
 const equiv=family(k,{balance:true});
 assert.deepEqual(sub(j).job.worldDescription,sub(equiv).job.worldDescription);
 const machine=installConnected(redo,second.artifact);
 assert.equal(machine.current().address,'apply:two');
 const row=second.artifact.image.rows[second.artifact.image.start], lab=JSON.parse(Object.keys(row.exits)[0]);
 assert.equal(machine.receive(lab,'1').status,'done');
 const turn=family(k,{wire:2}), impossible=compileConnected(turn,{capabilities:q});
 assert.equal(impossible.status,'original-first-hold-obstruction',JSON.stringify(impossible).slice(0,1800));
 assert.equal(checkFirstHoldObstruction(turn,impossible.obstruction).status,'verified-original-first-hold-obstruction');
 const forgery=structuredClone(impossible.obstruction);
 forgery.paths.one.value='0';
 assert.equal(checkFirstHoldObstruction(turn,forgery).status,'invalid-connected-obstruction');
 metrics.push({scale:k,survivingRows:Object.values(q.components).map(z=>z.relation.length),
    original:ref.job.worldDescription.modes.one.drift,revised:opposite.job.worldDescription.modes.one.drift,
    countertrajectories:Object.keys(impossible.obstruction.paths).length});
}

const C=family(1), corrupted=componentCapabilities(C).capabilities;
corrupted.components.A.relation=[];
assert.match(compileConnected(C,{capabilities:corrupted}).reason,/projection differs/);
const inconsistent=family(1);
inconsistent.world.connections.push({kind:'identify',ports:['B.p0','B.p1']});
assert.equal(compileConnected(inconsistent).status,'inconsistent-on-declared-execution-scope');
const ghost=family(1);ghost.target.reports=['A.ghost'];
assert.equal(compileConnected(ghost).status,'ambiguous-connected-execution');
const unstable=family(1);unstable.target.reports=['A.driveView'];
assert.equal(compileConnected(unstable).status,'unsupported-native-observation-chart');
const missing=family(1);missing.world.components.A.laws=null;
assert.equal(compileConnected(missing).status,'connected-law-incomplete');
const tooThin=family(1);tooThin.analysis.precision={order:0,segments:1};
assert.equal(compileConnected(tooThin).status,'connected-continuous-not-certified','outer analysis failure is not native impossibility');

const noise=family(1,{disturbance:true}), noiseCheck=ok(noise);
const functionLaw=sub(noise).job.worldDescription.modes.one;
// The same instantaneous disturbance is shared by the two derivative
// coordinates, an authored correlated hull instead of a Cartesian box.
assert.deepEqual(functionLaw.disturbances,[['0','0'],['1/64','1/64']]);
assert.equal(noiseCheck.artifact.image.rows[noiseCheck.artifact.image.start].port,'apply:one');

const W=family(1,{weighted:true}), X=family(1,{weighted:true,wire:1});
const a=ok(W), b=ok(X);
assert.deepEqual(a.lower,['3/4']);assert.deepEqual(b.lower,['1']);
assert.equal(a.artifact.image.rows[a.artifact.image.start].port,'apply:wide');
assert.equal(b.artifact.image.rows[b.artifact.image.start].port,'apply:fixed');
assert.equal(checkConnectedOriginal(X,a.artifact.image).status,'connected-original-not-certified');
const driver=installConnected(W,a.artifact);
assert.equal(driver.current().address,'apply:wide');
const token=Object.keys(a.artifact.image.rows[a.artifact.image.start].exits)[0];
const [[report,sample]]=JSON.parse(token).map(JSON.parse);
assert.equal(driver.receive({report,sample,elapsed:'1'}).status,'done');

// A second structural direction: before the mandatory probe, the two
// initial fibers require later opposite holds, with the same safety
// and terminal clauses. The actual connected algebraic read resolves
// the difference only after the probe. It is not a proof-only state.
const fb=family(1);
fb.world.modes={probe:{held:{'A.u':'3'},disturbances:[{}]},raise1:{held:{'A.u':'-1'},disturbances:[{}]},
  raise3:{held:{'A.u':'-3'},disturbances:[{}]}};
fb.target.holds=Object.fromEntries(Object.keys(fb.world.modes).map(k=>[k,['1','1']]));
fb.target.ports=Object.keys(fb.world.modes).map(op=>({kind:'command',op,address:'apply:'+op}));
fb.specification.procedure={op:'seq',terms:[{op:'act',name:'probe'},{op:'choose',names:['raise1','raise3']}]};
fb.specification.flowGoal=[fac({'A.x':'1'},'-7/4'),fac({'A.x':'-1'},'9/4')];
fb.initial=['1','2'].map(y=>({box:{'A.x':['0','0'],'B.y':[y,y]},g:0,w:'1'}));
fb.analysis.grid={'A.x':['-8','-33/8','-31/8','-49/16','-47/16','-9/4','-33/16','-31/16','-7/4','-1/64','1/64','1/8','8'],
  'B.sense':['-8','-33/16','-31/16','-17/16','-15/16','-1/16','1/16','15/16','17/16','127/64','129/64','191/64','193/64','8']};
const adapted=ok(fb), first=adapted.artifact.image.rows[adapted.artifact.image.start];
assert.equal(first.port,'apply:probe');
assert.deepEqual(new Set(Object.values(first.exits).map(pc=>adapted.artifact.image.rows[pc].port)),new Set(['apply:raise1','apply:raise3']));
const blind=structuredClone(fb);blind.target.reports=[];
blind.analysis.grid['B.y']=fb.analysis.grid['B.sense'].map(x=>{
   const [n,d=1n]=x.split('/').map(BigInt);
   return show(Q(n-d,d));
});
assert.equal(compileConnected(blind).status,'connected-continuous-not-certified');
console.log(JSON.stringify({status:'fixed-connected-continuous-conformance-passed',metrics,
   noise:functionLaw.disturbances,mixed:{before:a.lower,after:b.lower},adaptation:Object.keys(first.exits)}));
