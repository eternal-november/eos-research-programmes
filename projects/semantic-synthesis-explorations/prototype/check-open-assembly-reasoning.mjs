import assert from 'node:assert/strict';
import {mkdtempSync,writeFileSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {checkOpenAssembly,installOpenAssembly} from './open-assembly.mjs';
import {family,hiddenQuiescence} from './check-open-assembly.mjs';
import {generateProjectionCertificate as generate,replayProjectionCertificate as replay,
 classifyProjectionObstruction as classify} from './open-assembly-projection.mjs';
import {synthesizeOpenAssembly as synthesize} from './open-assembly-synthesis.mjs';

const clone=structuredClone;
const scopes=[
 ['plant:v','plant:valid','plant:done','protocol','pending','memory:A'],
 ['protocol','pending','memory:A','memory:B'],
];
const split=[['plant:v','plant:valid','plant:done','protocol','pending'],['memory:A','memory:B','protocol','pending']];
const full=[['plant:v','plant:valid','plant:done','protocol','pending','memory:A','memory:B']];

{
 const {job,image}=family([1,0]);
 const p=generate(job,image,scopes);
 assert.equal(p.status,'projection-invariant-generated',JSON.stringify(p));
 const checked=replay(job,image,scopes,p.certificate);
 assert.equal(checked.status,'projection-invariant-verified',JSON.stringify(checked));
 assert.equal(checked.region,p.region);
 const changed=clone(p.certificate);changed.factors[0]=[];
 assert.equal(replay(job,image,scopes,changed).status,'projection-certificate-invalid');
 const other=clone(job);other.specification.accept=true;
 assert.equal(replay(other,image,scopes,p.certificate).status,'projection-certificate-invalid');
 assert.equal(generate(job,image,scopes,{maxCarrier:1}).status,'projection-unresolved');
 const weak=generate(job,image,split);
 assert.equal(weak.status,'projection-obstruction-generated',JSON.stringify(weak));
 assert.ok(weak.certificate.derivation.some(n=>n.rule==='join'));
 const insufficient=classify(job,image,split,weak.certificate);
 assert.equal(insufficient.status,'proof-scope-inadequate',JSON.stringify(insufficient));
 const forged=clone(weak.certificate);forged.derivation.find(x=>x.rule==='join').facts=[];
 assert.equal(replay(job,image,split,forged).status,'projection-certificate-invalid');
}
{
 const {job,image}=family([1,0],{delivery:'mute'});
 const p=generate(job,image,full);
 assert.equal(p.status,'projection-obstruction-generated',JSON.stringify(p));
 const concrete=classify(job,image,full,p.certificate);
 assert.equal(concrete.status,'fixed-assembly-refuted',JSON.stringify(concrete));
 assert.ok(concrete.native.witness.trace.length>0);
 const wrong=clone(job);delete wrong.target.delivery.permute;
 assert.equal(generate(wrong,image,scopes).status,'projection-unresolved');
}
{
 const {job,image}=family([0,1],{delivery:'late'});
 job.target.protocol={start:0,rows:[{grants:{A:1},events:[]},{grants:{B:2},events:[]},
   {grants:{A:3},events:[]},{grants:{},events:[]}]};
 const p=generate(job,image,full);
 assert.equal(replay(job,image,full,p.certificate).status,'projection-invariant-verified');
 const queueSplit=[[...full[0].filter(k=>k!=='pending')],['pending']];
 const lost=generate(job,image,queueSplit);
 assert.equal(lost.status,'projection-obstruction-generated',JSON.stringify(lost));
 assert.equal(classify(job,image,queueSplit,lost.certificate).status,'proof-scope-inadequate');
}

function constrainedRows(job,image){
 const labels=Object.fromEntries(job.target.actors.map(({id})=>[id,new Set()]));
 for(const init of job.initial)init.delivered.forEach((xs,i)=>xs.forEach(r=>labels[job.target.actors[i].id].add(r)));
 for(const rows of Object.values(job.target.delivery))for(const row of rows)for(const ms of row.alternatives)
   for(const {actor,report} of ms)labels[actor].add(report);
 return {kind:'open-local-sketch/v1',actors:Object.fromEntries(Object.entries(image.actors).map(([id,p])=>[id,{
   start:p.start,rows:p.rows.map((r,i)=>({final:r.final,issues:[{command:r.command,after:r.after}],
     reports:Object.fromEntries([...labels[id]].map(l=>[l,[Object.hasOwn(r.on,l)?r.on[l]:i]]))}))
 }]))};
}

function staged(delivery,allowIdentity){
 const {job,image}=family([1,0],{delivery}),w=job.worldDescription;
 w.modules.M.drain={read:{},write:{},cases:[{when:{},outcomes:[{label:'end',patch:{}}]}]};
 w.sync.drain={with:[['M','drain']],report:'M'};
 job.target.delivery.drain=[{raw:'end',alternatives:[[]]}];
 // Both legal placements of the peer effect relative to the second A
 // command are retained. A's first report does not announce that choice.
 job.target.protocol={start:0,rows:[{grants:{A:1},events:[]},{grants:{A:2,B:3},events:[]},
   {grants:{B:4},events:[]},{grants:{A:4},events:[]},
   {grants:{},events:[{name:'release',op:'drain',next:5}]},{grants:{},events:[]}]};
 if(allowIdentity){
   w.modules.M.identity=clone(family([0,1]).job.worldDescription.modules.M.permute);
   w.sync.identity={with:[['M','identity']],report:'M'};
   job.target.actors[1].ports.identity='p:identity';
   job.target.delivery.identity=clone(job.target.delivery.permute);
 }
 const sketch=constrainedRows(job,image);
 sketch.actors.A.rows[0].issues.push({command:'read',after:0});
 for(const row of [2,3])sketch.actors.A.rows[row].issues=[{command:'use:0',after:4},{command:'use:1',after:4}];
 for(const report of ['seen:0','seen:1'])sketch.actors.A.rows[1].reports[report]=[2,3];
 if(allowIdentity)sketch.actors.B.rows[0].issues.push({command:'identity',after:1});
 return {job,sketch};
}

function enumerate(job,sketch){
 // Independent search algorithm over the fully explicit grammar used in
 // this conformance check; no partial replay or certificate producer.
 const variables=[],image={kind:'local-controller-assembly/v1',actors:{}};
 for(const [actor,p] of Object.entries(sketch.actors)){
   image.actors[actor]={start:p.start,rows:p.rows.map((r,i)=>{
     const row={command:null,after:null,final:r.final,on:{}};
     variables.push([r.issues,v=>Object.assign(row,v)]);
     for(const [label,domain] of Object.entries(r.reports))variables.push([domain,v=>row.on[label]=v]);
     return row;
   })};
 }
 let checked=0,verified=0,installable=0;
 function search(i){
   if(i<variables.length){const [vs,set]=variables[i];for(const v of vs){set(v);search(i+1);}return;}
   checked++;
   const c=checkOpenAssembly(job,image);
   assert.ok(['verified-open-assembly','open-assembly-rejected'].includes(c.status),JSON.stringify(c));
   if(c.status==='verified-open-assembly'){
     verified++;
     if(installOpenAssembly(job,image).status==='ready')installable++;
   }
 }
 search(0);
 return {checked,verified,installable};
}

const totals=[];
for(const [delivery,allowIdentity,expected] of [
 ['now',true,true],['mute',false,false],['late',false,false],['late',true,true],
]){
 const {job,sketch}=staged(delivery,allowIdentity),direct=enumerate(job,sketch),result=synthesize(job,sketch);
 assert.equal(direct.installable>0,expected,JSON.stringify(direct));
 assert.equal(result.status,expected?'open-assembly-synthesized':'no-installable-policy-in-local-sketch',JSON.stringify(result));
 if(expected){
   assert.equal(result.image.actors.A.rows[0].after,1); // Unknown own post-issue memory, not an observed peer action.
   assert.equal(checkOpenAssembly(job,result.image).status,'verified-open-assembly');
   assert.equal(installOpenAssembly(job,result.image).status,'ready');
   if(delivery==='late')assert.equal(result.image.actors.B.rows[0].command,'identity');
   else{
     // The proof and synthesis get joined only here. Neither producer
     // invokes the other, and installation used the exact gate already.
     const p=generate(job,result.image,full);
     assert.equal(replay(job,result.image,full,p.certificate).status,'projection-invariant-verified');
   }
 }
 totals.push({delivery,allowIdentity,...direct});
}
{
 const {job,image}=hiddenQuiescence(false),grammar=constrainedRows(job,image);
 const candidate=synthesize(job,grammar),direct=enumerate(job,grammar);
 assert.equal(direct.verified,1);assert.equal(direct.installable,0);
 assert.equal(candidate.status,'no-installable-policy-in-local-sketch');
 assert.equal(candidate.summary.semanticPrunes,0);assert.ok(candidate.firstAmbiguity.witness);
 const revealed=hiddenQuiescence(true);
 assert.equal(synthesize(revealed.job,constrainedRows(revealed.job,revealed.image)).status,'open-assembly-synthesized');
 const a=generate(job,image,full);
 assert.equal(replay(job,image,full,a.certificate).status,'projection-invariant-verified');
 assert.equal(installOpenAssembly(job,image).status,'open-assembly-install-unresolved');
}
{
 const {job,sketch}=staged('now',true);
 assert.equal(synthesize(job,sketch,{maxSearchNodes:1}).status,'open-assembly-synthesis-unresolved');
 assert.equal(synthesize(job,sketch,{maxObservationPairs:1}).status,'open-assembly-synthesis-unresolved');
 const bad=clone(sketch);bad.actors.B.rows[0].issues[0].command='read';
 assert.equal(synthesize(job,bad).status,'open-assembly-synthesis-unresolved');
 const unauth=clone(sketch);unauth.actors.B.rows[0].reports['seen:1']=[1];
 assert.equal(synthesize(job,unauth).status,'open-assembly-synthesis-unresolved');
}
if(process.argv.includes('--portable')){
 const dir=mkdtempSync(join(tmpdir(),'ss-local-sketch-'));
 try{
   const {job,sketch}=staged('now',true),cli=fileURLToPath(new URL('./portable.mjs',import.meta.url));
   const j=join(dir,'job.json'),s=join(dir,'sketch.json'),a=join(dir,'image.json');
   writeFileSync(j,JSON.stringify(job));writeFileSync(s,JSON.stringify(sketch));
   const call=(args,input)=>spawnSync(process.execPath,[cli,...args],{encoding:'utf8',input});
   const compiled=call(['synthesize',j,s]);assert.equal(compiled.status,0,compiled.stdout+compiled.stderr);writeFileSync(a,compiled.stdout);
   assert.equal(call(['check',j,a]).status,0);
   const artifact=JSON.parse(compiled.stdout);
   const b=artifact.image.actors.B.rows[0].command;
   const lines=[{initial:[[],[]]},{grant:'A'},{delivered:[['seen:0'],[]]},{grant:'B'},
     {delivered:[[b==='identity'?'changed:0':'changed:1'],[]]},
     {grant:'A'},{delivered:[['settled'],[]]},{event:'release'},{delivered:[[],[]]}];
   const ran=call(['run',j,a],lines.map(JSON.stringify).join('\n')+'\n');
   assert.equal(ran.status,0,ran.stdout+ran.stderr);
   const outputs=ran.stdout.trim().split('\n').map(JSON.parse);
   assert.deepEqual(outputs.filter(x=>x.status==='command').map(x=>x.address),
     ['p:read','p:'+b,b==='identity'?'p:use:0':'p:use:1']);
   assert.equal(outputs.at(-1).status,'done');
 }finally{rmSync(dir,{recursive:true,force:true});}
}
process.stdout.write(JSON.stringify({status:'open-assembly-reasoning-conformance-passed',comparison:totals})+'\n');
