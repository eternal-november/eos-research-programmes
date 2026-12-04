import assert from 'node:assert/strict';
import {elaborateStochasticConnected as elaborate,compileStochasticConnected as compile,
 checkedStochasticConnected as check,installStochasticConnected as install} from './stochastic-connected-affine.mjs';
import {checkProposedImage} from './verify-installed.mjs';
import {mkdtempSync,writeFileSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';

const clone=structuredClone,C='coordinate',pm=[-1,1],N=[-3,-1,1,3],F=[-6,-4,-2,0,2,4,6];
const law=(terms,equals='0')=>({quantity:C,terms,equals});
const at=(i,p)=>[i,p];
const joinPair=(...ports)=>({identify:ports});
const inputPort=op=>({kind:'command',op,address:'port:'+op});
const atom=(d,e,mass='1')=>({draw:{d,e},mass});
const biases=N.map(v=>'select'+v), raw=x=>'r'+x;
const noDraw={given:[],draws:{},scale:'1',cases:[{when:{},atoms:[{draw:{},mass:'1'}]}]};
const probeDraws={d:{sort:'B',port:at('Q','d')},e:{sort:'B',port:at('Q','e')}};
function source(heavy,light,{aligned=true,diagonal=true}={}){
 const components={
   X:{ports:{in:C,out:C},latent:{gauge:C},laws:[law({out:'2',in:'-1'})]},
   Y:{ports:{in:C,out:C},latent:{},laws:[law({out:'2',in:'-1'})]},
   Probe:{ports:{in:C,d:C,e:C,raw:C,trace:C},latent:{},laws:[
     law({raw:'1',in:'-2',d:'-1',e:'1'}),law({trace:'1',d:'-1',e:'-1'})]},
   Commit:{ports:{x:C,y:C,b:C,out:C,ack:C},latent:{},laws:[
     law({out:'1',x:'-2',y:'-4',b:'-1'}),law({ack:'1'})]},
   ...Object.fromEntries(N.map(b=>['B'+b,{ports:{out:C},latent:{},laws:[law({out:'1'},String(b))]}]))
 };
 const operations={probe:{instances:{P:'X',Q:'Probe'},connect:[joinPair(at('P','out'),at('Q','in'))],
   read:{x:at('P','in')},write:{log:at('Q','raw'),trace:at('Q','trace')},
   report:{at:at('Q','raw'),codes:Object.fromEntries(N.map(n=>[String(n),raw(n)]))},
   disabled:[],behavior:'functional'}};
 for(const b of N)operations['select'+b]={instances:{X:'X',Y:'Y',S:'Commit',B:'B'+b},
   connect:[joinPair(at('X','out'),at('S','x')),joinPair(at('Y','out'),at('S','y')),joinPair(at('B','out'),at('S','b'))],
   read:{x:at('X','in'),y:at('Y','in')},write:{value:at('S','out')},report:{at:at('S','ack'),codes:{0:'ack'}},
   disabled:[],behavior:'functional'};
 const commands=['probe',...biases];
 const floors=[String(2*heavy)];
 const source={kind:'stochastic-connected-affine',world:{profile:'exact-rational-boundary/v1',
   quantities:[C],sorts:{B:{quantity:C,values:pm},N:{quantity:C,values:[...N,0]},T:{quantity:C,values:[-2,0,2]},
     F:{quantity:C,values:F}},cells:{x:'B',y:'B',log:'N',trace:'T',value:'F'},components,operations},
   uncertainty:{authority:'full-state-after-command',persistent:['x','y'],
     menus:Object.fromEntries(commands.map(op=>[op,[op]])),
     lotteries:{probe:{given:[],draws:probeDraws,scale:'2',cases:[
       {when:{},atoms:pm.map(d=>atom(d,diagonal?d:-d))}]},
       ...Object.fromEntries(biases.map(n=>[n,clone(noDraw)]))}},
   initial:pm.flatMap(x=>pm.map(y=>({x:{x,y,log:0,trace:0,value:0},g:0,w:String((x===y)===aligned?heavy:light)}))),
   target:{ports:commands.map(inputPort),delivered:{probe:N.map(v=>({raw:raw(v),report:raw(v),delay:0})),
     ...Object.fromEntries(biases.map(n=>[n,[{raw:'ack',report:'ack',delay:0}]]))}},
   specification:{procedure:{op:'seq',terms:[{op:'act',name:'probe'},{op:'choose',names:biases}]},
     accept:true,score:['indicator',['eq',['field','value','int'],0]],floors}};
 return source;
}

// Independently stated closed laws, over both cuts. Neither equation
// interpreter supplies these rows or the expected score calculation.
function monolithic(s,{diagonal=true}={}){
 const probe={read:{x:'B'},write:{log:'N',trace:'T'},scale:'2',cases:pm.map(x=>({when:{x},
   outcomes:pm.map(d=>{const e=diagonal?d:-d,log=x+d-e;
     return {label:raw(log),patch:{log,trace:d+e},mass:'1'};})}))};
 const ops={probe,...Object.fromEntries(N.map(b=>['select'+b,{read:{x:'B',y:'B'},write:{value:'F'},scale:'1',
   cases:pm.flatMap(x=>pm.map(y=>({when:{x,y},outcomes:[{label:'ack',patch:{value:x+2*y+b},mass:'1'}]})))}]))};
 return {semantics:'weighted',interpretation:'exact',
   worldDescription:{kind:'stochastic-authority',authority:s.uncertainty.authority,menus:clone(s.uncertainty.menus),
     plant:{semantics:'weighted',sorts:Object.fromEntries(Object.entries(s.world.sorts).map(([k,v])=>[k,v.values])),
       cells:s.world.cells,modules:{Connected:ops},bind:{Connected:Object.fromEntries(Object.keys(s.world.cells).map(k=>[k,k]))},
       sync:Object.fromEntries(Object.keys(ops).map(k=>[k,{with:[['Connected',k]],report:'Connected'}]))}},
   target:s.target,specification:s.specification,initial:s.initial.map(i=>({...i,w:BigInt(i.w)})),
   premises:Object.fromEntries(['initial','mission',...Object.keys(ops).flatMap(k=>['world:'+k,'target:'+k])].map(k=>[k,k]))};
}
const score=(s,f)=>s.initial.reduce((n,i)=>n+
 (i.x.x+2*i.x.y+f(i.x.x)===0?Number(i.w):0),0);
function exactBest(s,available){
 let best=-Infinity;
 for(const left of N)for(const right of (available?N:[left]))
   best=Math.max(best,score(s,x=>x===-1?left:right));
 return best;
}
const marginal=(s,name)=>pm.map(v=>s.initial.filter(i=>i.x[name]===v).reduce((n,i)=>n+Number(i.w),0));
const goals=[];
for(const [h,l] of [[3,1],[5,2],[8,3]]){
 const early=source(h,l),changed=source(h,l,{aligned:false});
 const p=elaborate(early),d=elaborate(early,{method:'direct'});
 assert.equal(p.status,'stochastic-connected-elaborated',JSON.stringify(p,(_,v)=>typeof v==='bigint'?String(v):v));assert.deepEqual(p.input,d.input);
 assert.deepEqual(p.input.worldDescription,monolithic(early).worldDescription);
 assert.deepEqual(marginal(early,'x'),marginal(changed,'x'));
 assert.deepEqual(marginal(early,'y'),marginal(changed,'y'));
 assert.equal(exactBest(early,true),2*h);assert.equal(exactBest(changed,true),2*h);
 assert.equal(exactBest(early,false),h);
 const left=compile(early),right=compile(changed);
 for(const r of [left,right]){
   assert.equal(r.status,'stochastic-connected-synthesized',JSON.stringify(r));
   assert.deepEqual(r.value,[String(2*h)]);
 }
 const formerly=check(changed,left.image);
 assert.equal(formerly.status,'stochastic-authority-threshold-failed');
 assert.deepEqual(formerly.value,[String(2*l)]);
 assert.deepEqual(checkProposedImage(monolithic(early),left.image).claimed,[String(2*h)]);
 assert.deepEqual(checkProposedImage(monolithic(changed),right.image).claimed,[String(2*h)]);
 for(const x of pm){
   const a=install(early,left.image),b=install(changed,right.image);
   assert.equal(a.current().address,'port:probe');assert.equal(b.current().address,'port:probe');
   assert.equal(a.receive([raw(x)]).address,'port:select'+(-3*x));assert.equal(b.receive([raw(x)]).address,'port:select'+x);
   assert.equal(a.receive(['ack']).status,'done');assert.equal(b.receive(['ack']).status,'done');
 }
 const late=clone(early);
 for(const r of late.target.delivered.probe)r.delay=1;
 assert.equal(compile(late).status,'no-verified-authority-controller');
 late.specification.floors=[String(h)];
 const fair=compile(late);
 assert.equal(fair.status,'stochastic-connected-synthesized');
 assert.deepEqual(fair.value,[String(h)]);
 const streaming=install(late,fair.image);
 assert.equal(streaming.receive([]).status,'command');
 assert.equal(streaming.receive([raw(1),'ack']).status,'done');
 goals.push({early:left.value,couplingChange:formerly.value,late:fair.value});
}

const original=source(3,1), other=source(3,1,{diagonal:false});
assert.deepEqual(elaborate(other).input.worldDescription,monolithic(other,{diagonal:false}).worldDescription);
// Coalesce multiple atoms onto the same exposed tuple; multiplicity only
// changes mass, not the outcome count or an extra observable signal.
const split=clone(original);
split.uncertainty.lotteries.probe.scale='4';
split.uncertainty.lotteries.probe.cases[0].atoms=[atom(-1,-1),atom(-1,-1),atom(1,1,'2')];
const m=elaborate(split).input.worldDescription.plant.modules.Connected.probe;
assert.deepEqual(m.cases[0].outcomes.map(x=>x.mass),['2','2']);
assert.deepEqual(compile(split).value,['6']);
const conditional=clone(original);const L=conditional.uncertainty.lotteries.probe;
L.given=['y'];L.scale='4';L.cases=pm.map(y=>({when:{y},atoms:[atom(-1,-1,y===-1?'3':'1'),atom(1,1,y===1?'3':'1')]}));
const c=elaborate(conditional).input.worldDescription.plant.modules.Connected.probe;
assert.deepEqual(c.read,{x:'B',y:'B'});
assert.deepEqual(c.cases.map(r=>[r.when,r.outcomes.map(z=>z.mass)]),
 pm.flatMap(x=>pm.map(y=>[{x,y},y===1?['1','3']:['3','1']])));
assert.deepEqual(compile(conditional).value,['6']);
const missing=clone(conditional);missing.uncertainty.lotteries.probe.cases.pop();
assert.equal(compile(missing).status,'stochastic-connected-unresolved');
const incoherent=clone(original);
incoherent.world.operations.probe.connect.push(joinPair(at('Q','d'),at('Q','e')));
assert.equal(compile(incoherent).status,'stochastic-connected-synthesized'); // absent mixed atoms cannot introduce a cut
incoherent.uncertainty.lotteries.probe.cases[0].atoms=[atom(-1,-1),atom(-1,1)];
const inconsistent=compile(incoherent);
assert.equal(inconsistent.status,'unrealizable-connected-positive-atom',JSON.stringify(inconsistent));
assert.equal(inconsistent.detail.reason,'inconsistent-affine-connection');
assert.deepEqual(inconsistent.detail.draw,{d:-1,e:1});
const ambiguous=clone(original);ambiguous.world.components.Probe.laws.shift();
assert.equal(compile(ambiguous).detail.reason,'underdetermined-affine-boundary');
const malformed=clone(original);malformed.uncertainty.lotteries.probe.cases[0].atoms.pop();
assert.equal(compile(malformed).status,'invalid-stochastic-connected-source');
const demonic=clone(original);demonic.world.operations.probe.behavior='demonic-support';
 assert.equal(compile(demonic).status,'stochastic-connected-unresolved');
const tenure=clone(original);tenure.uncertainty.authority='fixed-at-start';
 assert.equal(compile(tenure).status,'stochastic-connected-unresolved');
const forget=clone(original);forget.world.operations.probe.write.x=at('P','in');
assert.equal(compile(forget).status,'invalid-stochastic-connected-source');
assert.equal(compile(original,{maxBoundary:1}).status,'stochastic-connected-unresolved');
const game=clone(original);
game.world.operations.other=clone(game.world.operations.probe);
game.uncertainty.lotteries.other=clone(other.uncertainty.lotteries.probe);
game.uncertainty.menus.probe.push('other');
// Nature can choose the authored other lottery after issuing the same
// command. Its support includes aliased readings with opposite bindings.
game.target.delivered.probe=[{raw:raw(-3),report:raw(-1),delay:0},{raw:raw(-1),report:raw(-1),delay:0},
 {raw:raw(1),report:raw(1),delay:0},{raw:raw(3),report:raw(1),delay:0}];
// This particular alias still keeps sign for the equal-draw case and
// cannot give a controller more information than the original lottery.
// The worse authored lottery must not be averaged or optimized away.
assert.equal(compile(game).status,'no-verified-authority-controller');

const dir=mkdtempSync(join(tmpdir(),'stochastic-connected-')), jp=join(dir,'job.json'),ip=join(dir,'image.json');
function cli(args,input){
 const r=spawnSync(process.execPath,[fileURLToPath(new URL('./portable.mjs',import.meta.url)),...args],{input,encoding:'utf8'});
 const lines=r.stdout.trim().split('\n').filter(Boolean).map(JSON.parse);
 assert.ok(lines.length,r.stderr);return {code:r.status,last:lines.at(-1)};
}
try{
 writeFileSync(jp,JSON.stringify(original));
 const v=cli(['compile',jp]);assert.equal(v.code,0,JSON.stringify(v));writeFileSync(ip,JSON.stringify(v.last));
 const c=cli(['check',jp,ip]);assert.equal(c.code,0,JSON.stringify(c));assert.deepEqual(c.last.value,['6']);
 const r=cli(['run',jp,ip],'{"delivered":["r1"]}\n{"delivered":["ack"]}\n');
 assert.equal(r.last.status,'done');
 writeFileSync(jp,JSON.stringify(source(3,1,{aligned:false})));
 assert.equal(cli(['check',jp,ip]).last.status,'stale-job');
}finally{rmSync(dir,{recursive:true,force:true});}
console.log(JSON.stringify({status:'stochastic-connected-affine-conformance-passed',goals}));
