import assert from 'node:assert/strict';
import {elaborateConnectedAffine as elaborate,synthesizeConnectedAffine as synth,
 checkConnectedAffine,installConnectedAffine} from './connected-affine.mjs';
import {checkOpenAssembly} from './open-assembly.mjs';
import {mkdtempSync,writeFileSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';

const clone=structuredClone,C='value',F='flow',codes={'-1':'negative','1':'positive'};
const map=(from,to,scalar)=>({from,to,scalar});
const law=(quantity,terms,equals='0')=>({quantity,terms,equals});
const at=(i,p)=>[i,p];
const packets=(pairs)=>pairs.map(([actor,report,delay=0])=>({actor,report,delay}));
const labelled=(raw,ps)=>({raw,alternatives:[packets(ps)]});
const req=xs=>Object.fromEntries(xs.map(n=>[n,'native:'+n]));

// Whole connected affine relation, not a domain-specific simulation.
// The half-valued unknowns solve a genuine cycle, and a typed orientation
// relation binds two distinct component flow ports.
function family(gain='1/2'){
 const sign=[-1,1],outs=[-2,-1,0,1,2],components={
   source:{ports:{base:C,out:C,return:C,f:F},latent:{freshGauge:C},laws:[
     law(C,{out:'1',base:'-1/4',return:gain==='0'?'0':'-'+gain}),
     law(F,{f:'1',base:map(C,F,'-1/2')})]},
   consumer:{ports:{in:C,back:C,f:F,bias:C,result:C},latent:{},laws:[
     law(C,{back:'1',in:'-1'}),law(C,{result:'1',in:'-1',f:map(F,C,'1'),bias:'-1'})]},
   minus:{ports:{out:C},latent:{},laws:[law(C,{out:'1'},'-1')]},
   plus:{ports:{out:C},latent:{},laws:[law(C,{out:'1'},'1')]},
   neutral:{ports:{out:C},latent:{},laws:[law(C,{out:'1'})]}
 };
 function operation(bias,learn){
   return {instances:{S:'source',U:'consumer',J:bias,Z:'neutral'},
     connect:[{identify:[at('S','out'),at('U','in')]},{identify:[at('S','return'),at('U','back')]},
       {balance:[{at:at('S','f'),sign:1},{at:at('U','f'),sign:1}]},
       {identify:[at('J','out'),at('U','bias')]}],
     read:{hidden:at('S','base')},write:learn?{log:at('U','result')}:{value:at('U','result')},
     report:learn?{at:at('U','result'),codes}:{at:at('Z','out'),codes:{0:'settled'}},
     disabled:[],behavior:'functional'};
 }
 return {kind:'connected-affine-open-assembly',
   world:{profile:'exact-rational-boundary/v1',quantities:[C,F],sorts:{H:{quantity:C,values:sign},O:{quantity:C,values:outs}},
     cells:{hidden:'H',log:'O',value:'O'},components,operations:{learn:operation('neutral',true),
       plus:operation('plus',false),minus:operation('minus',false)}},
   initial:sign.map(hidden=>({x:{hidden,log:0,value:0},delivered:[['start'],['start']]})),
   target:{actors:[{id:'A',ports:req(['learn'])},{id:'B',ports:req(['plus','minus'])}],
     protocol:{start:0,rows:[{grants:{A:1},events:[]},{grants:{B:2},events:[]},{grants:{},events:[]}]},
     delivery:{learn:['negative','positive'].map(raw=>labelled(raw,[['A','read'],['B','bit:'+raw],['B','read']])),
       plus:[labelled('settled',[['A','end'],['B','end']])],minus:[labelled('settled',[['A','end'],['B','end']])]}},
   specification:{invariant:true,completion:'sure',accept:['eq',['field','value','int'],0]}};
}
// Independent authored closed equations: solving the two half-coupled
// equations gives y=hidden+bias. This comparator is not the code's direct
// solver and does not read any generated cases.
function monolithic(source){
 const read={hidden:'H'},ops=Object.fromEntries([['learn','log',0],['plus','value',1],['minus','value',-1]].map(([op,field,b])=>[op,{
   read,write:{[field]:'O'},cases:[-1,1].map(hidden=>({when:{hidden},
     outcomes:[{label:op==='learn'?codes[hidden]:'settled',patch:{[field]:hidden+b}}]}))}]));
 return {kind:'open-controller-assembly',target:clone(source.target),initial:clone(source.initial),specification:clone(source.specification),
   worldDescription:{semantics:'support',sorts:{H:[-1,1],O:[-2,-1,0,1,2]},cells:{hidden:'H',log:'O',value:'O'},
     modules:{Connected:ops},bind:{Connected:{hidden:'hidden',log:'log',value:'value'}},
     sync:Object.fromEntries(Object.keys(ops).map(name=>[name,{with:[['Connected',name]],report:'Connected'}]))}};
}

const original=family(),projection=elaborate(original),direct=elaborate(original,{method:'direct'});
assert.equal(projection.status,'connected-affine-elaborated',JSON.stringify(projection));
assert.equal(direct.status,'connected-affine-elaborated',JSON.stringify(direct));
assert.deepEqual(projection.job,direct.job);
assert.deepEqual(projection.job,monolithic(original));
assert.ok(projection.summary.latentFree.learn>0);
for(const [ret,entry] of [['0','-1/2'],['-1/5','-2/5'],['-2/3','-1/6'],['-3/4','-1/8'],
 ['-7/8','-1/16'],['3/2','-5/4']]){
 const v=clone(original);
 const term=v.world.components.source.laws[0].terms;term.return=ret;term.base=entry;
 for(const op of Object.values(v.world.operations))op.connect.reverse();
 for(const module of Object.values(v.world.components))module.laws.reverse();
 const a=elaborate(v),b=elaborate(v,{method:'direct'});
 assert.equal(a.status,'connected-affine-elaborated',JSON.stringify(a));
 assert.deepEqual(a.job,monolithic(original));assert.deepEqual(b.job,a.job);
}
const answer=synth(original);
assert.equal(answer.status,'connected-affine-synthesized',JSON.stringify(answer));
assert.equal(checkOpenAssembly(monolithic(original),answer.image).status,'verified-open-assembly');
for(const x of [-1,1]){
 const m=installConnectedAffine(original,answer.image);
 assert.equal(m.status,'ready');
 assert.equal(m.initialize([['start'],['start']]).status,'open');
 assert.equal(m.begin('grant','A').address,'native:learn');
 assert.equal(m.receive([['read'],['bit:'+codes[x],'read']]).status,'open');
 assert.equal(m.begin('grant','B').address,x<0?'native:plus':'native:minus');
 assert.equal(m.receive([['end'],['end']]).status,'done');
}

const reverse=clone(original);
reverse.world.components.reversed=clone(reverse.world.components.source);
reverse.world.components.reversed.laws[0].terms.base='1/4';
reverse.world.components.reversed.laws[1].terms.base=map(C,F,'1/2');
for(const op of ['plus','minus'])reverse.world.operations[op].instances.S='reversed';
assert.equal(checkConnectedAffine(reverse,answer.image).reason,'terminal assertion violated');
const reversed=synth(reverse);assert.equal(reversed.status,'connected-affine-synthesized');
const shifted=monolithic(original);
for(const op of ['plus','minus'])for(const c of shifted.worldDescription.modules.Connected[op].cases)
 c.outcomes[0].patch.value-=2*c.when.hidden;
assert.equal(checkOpenAssembly(shifted,reversed.image).status,'verified-open-assembly');
assert.equal(checkOpenAssembly(shifted,answer.image).reason,'terminal assertion violated');

const grammar={kind:'open-local-sketch/v1',actors:Object.fromEntries(Object.entries(answer.image.actors).map(([id,p])=>
 [id,{start:p.start,rows:p.rows.map(r=>({final:r.final,
   issues:id==='B'&&r.command!==null?['plus','minus'].map(command=>({command,after:r.after})):
     [{command:r.command,after:r.after}],
   reports:Object.fromEntries(Object.entries(r.on).map(([k,v])=>[k,[v]]))}))}]))};
assert.equal(synth(reverse,grammar).status,'connected-affine-synthesized');

const lose=clone(original);
for(const r of lose.target.delivery.learn)r.alternatives[0][1].delay=1;
assert.equal(synth(lose).status,'no-policy-in-framed-hierarchy');
assert.equal(checkConnectedAffine(lose,answer.image).status,'open-assembly-rejected');
const errors=[];
function both(source,status){
 const a=elaborate(source),b=elaborate(source,{method:'direct'});
 assert.equal(a.status,status,JSON.stringify(a));
 assert.equal(b.status,status,JSON.stringify(b));
 if(status!=='connected-affine-elaborated')assert.deepEqual(a,b);
 errors.push(status);return a;
}
both(family('1'),'inconsistent-affine-connection');

const badCode=clone(original);
delete badCode.world.operations.learn.report.codes['-1'];
both(badCode,'no-typed-affine-boundary');
const improper=clone(original);
improper.world.operations.learn.connect[0].identify[1]=at('U','f');
both(improper,'invalid-affine-source');

const extra=clone(original);
extra.world.components.loose=clone(extra.world.components.source);
extra.world.operations.learn.instances.S='loose';
extra.world.components.loose.laws[0].terms.base='0';
extra.world.components.loose.laws[0].terms.return='-1';
const under=both(extra,'underdetermined-affine-boundary');
assert.equal(under.detail.alternatives.length,2);
extra.world.operations.learn.behavior='demonic-support';
const demonic=both(extra,'connected-affine-elaborated');
const expected=[{label:'negative',patch:{log:-1}},{label:'positive',patch:{log:1}}];
for(const row of demonic.job.worldDescription.modules.Connected.learn.cases)
 assert.deepEqual(row.outcomes,expected);
assert.deepEqual(demonic.job,elaborate(extra,{method:'direct'}).job);
assert.equal(synth(extra).status,'no-policy-in-framed-hierarchy');
assert.equal(checkConnectedAffine(extra,answer.image).reason,'terminal assertion violated');

const explicit=clone(original);
explicit.world.components.one=clone(explicit.world.components.source);
explicit.world.components.one.laws.push(law(C,{base:'1'},'1'));
explicit.world.operations.learn.instances.S='one';
both(explicit,'inconsistent-affine-connection');
explicit.world.operations.learn.disabled=[{hidden:-1}];
const allowed=both(explicit,'connected-affine-elaborated');
assert.deepEqual(allowed.job.worldDescription.modules.Connected.learn.cases[0],{when:{hidden:-1},disabled:true});
assert.equal(checkConnectedAffine(explicit,answer.image).reason,'native command is disabled');

const same=clone(original);
// A second instance shares the very same persistent binding by equality.
// That is not a new independently sampled value or a dropped dependence.
same.world.components.source.laws[0].terms.base='-1/4';
same.world.operations.learn.instances.T='source';
same.world.operations.learn.connect.push({identify:[at('S','base'),at('T','base')]},
 {identify:[at('S','out'),at('T','out')]},{identify:[at('S','return'),at('T','return')]});
assert.deepEqual(both(same,'connected-affine-elaborated').job,projection.job);
assert.equal(synth(original,undefined,{maxBoundary:1}).status,'connected-affine-unresolved');

const dir=mkdtempSync(join(tmpdir(),'affine-connected-'));
const jp=join(dir,'job.json'),ip=join(dir,'image.json'),sp=join(dir,'sketch.json');
const portable=fileURLToPath(new URL('./portable.mjs',import.meta.url));
function cli(args,input){
 const r=spawnSync(process.execPath,[portable,...args],{encoding:'utf8',input});
 const values=r.stdout.trim().split('\n').filter(Boolean).map(JSON.parse);
 assert.ok(values.length,r.stderr);return {code:r.status,last:values.at(-1)};
}
try{
 writeFileSync(jp,JSON.stringify(original));const c=cli(['compile',jp]);assert.equal(c.code,0,JSON.stringify(c));
 writeFileSync(ip,JSON.stringify(c.last));assert.equal(cli(['check',jp,ip]).last.status,'verified-open-assembly');
 writeFileSync(sp,JSON.stringify(grammar));assert.equal(cli(['synthesize',jp,sp]).code,0);
 const xs=[{initial:[['start'],['start']]},{grant:'A'},{delivered:[['read'],['bit:negative','read']]},
   {grant:'B'},{delivered:[['end'],['end']]}];
 assert.equal(cli(['run',jp,ip],xs.map(JSON.stringify).join('\n')+'\n').last.status,'done');
 writeFileSync(jp,JSON.stringify(extra));assert.equal(cli(['check',jp,ip]).last.status,'stale-job');
 assert.equal(cli(['compile',jp]).last.status,'no-policy-in-framed-hierarchy');
}finally{rmSync(dir,{recursive:true,force:true});}
console.log(JSON.stringify({status:'connected-affine-conformance-passed',
 rank:projection.summary.latentFree,coefficients:projection.summary.residualRows,
 arithmetic:{projection:projection.summary.algebra,direct:direct.summary.algebra},errors}));
