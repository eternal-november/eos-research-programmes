import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {synthesizeProvider,certifyProvider,checkProvider,compileClient,checkClient,checkCapabilityAssembly,installCapabilityAssembly,cut} from './capability.mjs';
import {openAssemblyPlantModel} from '../open-assembly.mjs';
const clone=structuredClone,bit=k=>['field',k,'bool'],eq=(k,v)=>['eq',['field',k,typeof v==='string'?'text':'int'],v];
const node=(command=null,after=null,on={},final=false)=>({command,after,on,final});
// Algebraic conformance family: finite cyclic shared effects, independently
// chosen input transformations, persistent hidden state, repeated service.
// No domain-specific application or handwritten recovery policy is supplied.
function cyclic(n,m,{privateMode='seed',revealDelta=true,fixedDelta=null}={}){
 const D=Array.from({length:n},(_,i)=>i),N=Array.from({length:m},(_,i)=>i),F=['idle','asked','open','altered','closed'],B=[false,true];
 const sorts={D,N,F,B},fields={phase:'F',req:'D',reg:'D',result:'D',count:'N',valid:'B'},nativeFields={...fields,h:'D'};
 const tuple=names=>names.length?sorts[names[0][1]].flatMap(v=>tuple(names.slice(1)).map(t=>({[names[0][0]]:v,...t}))):[{}];
 const op=(read,write,f)=>({read,write,cases:tuple(Object.entries(read)).map(when=>{const out=f(when);return out===null?{when,disabled:true}:{when,outcomes:out};})});
 const out=(label,patch)=>[{label,patch}];
 const C={close:op({phase:'F'},{phase:'F'},({phase})=>phase==='idle'?out('closed',{phase:'closed'}):null)};
 for(const r of D)C['begin:'+r]=op({phase:'F'},{req:'D',phase:'F'},({phase})=>phase==='idle'?out('asked:'+r,{req:r,phase:'asked'}):null);
 for(const d of D)C['add:'+d]=op({phase:'F',reg:'D'},{reg:'D',phase:'F'},({phase,reg})=>phase==='open'?out('altered:'+d,{reg:(reg+d)%n,phase:'altered'}):null);
 const P={sample:op({phase:'F',h:'D',req:'D'},{reg:'D',phase:'F'},({phase,h,req})=>phase==='asked'?out('sample:'+h+':'+((h+req)%n),{reg:(h+req)%n,phase:'open'}):null)};
 for(const k of D)P['commit:'+k]=op({phase:'F',reg:'D',count:'N'},{result:'D',count:'N',valid:'B',phase:'F'},({phase,reg,count})=>phase==='altered'?out('idle',{result:reg,count:(count+1)%m,valid:k===reg,phase:'idle'}):null);
 const E={effect:op({phase:'F',reg:'D',count:'N'},{reg:'D',result:'D',count:'N',phase:'F'},({phase,reg,count})=>phase==='asked'?D.map(v=>({label:'open:'+v,patch:{reg:v,phase:'open'}})):phase==='altered'?out('idle',{result:reg,count:(count+1)%m,phase:'idle'}):null)};
 function world(cells,modules){return {semantics:'support',sorts,cells,modules,bind:Object.fromEntries(Object.entries(modules).map(([id,ps])=>[id,Object.fromEntries([...new Set(Object.values(ps).flatMap(p=>[...Object.keys(p.read),...Object.keys(p.write)]))].map(x=>[x,x]))])),sync:Object.fromEntries(Object.entries(modules).flatMap(([id,ps])=>Object.keys(ps).map(k=>[k,{with:[[id,k]],report:id}])))};}
 const ports=(xs,id)=>Object.fromEntries(xs.map(op=>[op,id+':'+op]));
 function target(isNative){
   const operations=isNative?{...C,...P}:{...C,...E};
   const delivery={};
   for(const [name,p] of Object.entries(operations)){
     const rows=new Map();
     for(const c of p.cases)for(const o of c.outcomes??[]){
       const q=Object.hasOwn(C,name)?1:0,phase=o.patch.phase,ds=[];
       if(name.startsWith('begin:'))ds.push({actor:'provider',report:'request:'+o.patch.req,delay:0});
       if(name.startsWith('add:')&&revealDelta)ds.push({actor:'provider',report:'delta:'+name.slice(4),delay:0});
       if(name==='sample'){
         const [_,h,v]=o.label.split(':');ds.push({actor:'provider',report:(privateMode==='seed'?'seed:'+h:'value:'+v),delay:0});
         ds.push({actor:'client',report:'value:'+o.patch.reg,delay:0});
       }
       if(name==='effect'&&phase==='open')ds.push({actor:'client',report:'value:'+o.patch.reg,delay:0});
       for(const actor of ['provider','client'])ds.push({actor,report:cut(q,phase),delay:0});
       rows.set(o.label,{raw:o.label,alternatives:[ds]});
     }
     delivery[name]=[...rows.values()];
   }
   return {actors:[{id:'provider',ports:ports(Object.keys(isNative?P:E),'p')},{id:'client',ports:ports(Object.keys(C),'c')}],protocol:{start:0,rows:[{grants:{client:1},events:[]},{grants:{provider:0},events:[]}]},delivery};
 }
 const start={phase:'idle',req:0,reg:0,result:0,count:0,valid:true},ds=[[cut(0,'idle')],[cut(0,'idle')]];
 const abstract={kind:'open-controller-assembly',worldDescription:world(fields,{C,E}),initial:[{x:start,delivered:ds}],target:target(false),specification:{invariant:bit('valid'),accept:true,completion:'safety'}};
 const native={kind:'open-controller-assembly',worldDescription:world(nativeFields,{C,P}),initial:D.map(h=>({x:{...start,h},delivered:ds})),target:target(true),specification:{invariant:bit('valid'),accept:true,completion:'safety'}};
 const boundary={kind:'open-capability-boundary/v1',assembly:abstract,provider:'provider',client:'client',phase:{field:'phase',idle:['idle','closed'],closed:['closed']},menus:{idle:['close',...D.map(r=>'begin:'+r)],asked:[],open:(fixedDelta===null?D:[fixedDelta]).map(d=>'add:'+d),altered:[],closed:[]},responseBound:3};
 return {kind:'open-capability-source/v1',native,boundary};
}
function ok(r,status){assert.equal(r.status,status,JSON.stringify(r));return r;}
function request(count,value){return {invariant:bit('valid'),accept:['and',eq('phase','closed'),eq('count',count),eq('result',value)]};}
function enact(source,p,c,seed){
 const runtime=ok(installCapabilityAssembly(source,p,c),'ready'),m=openAssemblyPlantModel(source.native);
 let state=clone(m.initial[seed]),step=0;const commands=[],trace={initial:clone(state.initial),steps:[]};runtime.initialize(state.initial);
 while(runtime.current().status!=='done'){
   assert(step++<100,'native runner must terminate');
   const offers=runtime.current().offers;assert.equal(offers.length,1);
   const offer=offers[0],actor=m.ids.indexOf(offer.actor),port=source.native.target.actors[actor].ports;
   const op=Object.keys(port).find(k=>port[k]===offer.address),move=m.menu(state).find(x=>x.actor===actor&&x.op===op);
   assert(move);commands.push(op);const start=runtime.begin('grant',offer.actor);assert.equal(start.address,offer.address);
   const result=m.step(state,move);assert.equal(result.edges.length,1);state=result.edges[0].to;
   trace.steps.push({kind:'grant',name:offer.actor,delivered:clone(result.edges[0].delivered)});runtime.receive(result.edges[0].delivered);
 }
 const invocations=commands.filter(op=>op.startsWith('begin:')).length;
 for(let i=0;i<invocations;i++){assert(commands[4*i].startsWith('begin:'));assert.equal(commands[4*i+1],'sample');assert(commands[4*i+2].startsWith('add:'));assert(commands[4*i+3].startsWith('commit:'));}
 assert.equal(commands.at(-1),'close');
 return {steps:step,result:state.x.result,count:state.x.count,invocations,trace};
}
const summary=[];
for(const [n,m] of [[2,3],[3,3]]){
 const s=cyclic(n,m),p=ok(synthesizeProvider(s),'provider-synthesized');
 ok(checkProvider(s,p.artifact),'provider-checked');
 // These are separately compiled jobs. Neither call receives native provider
 // source, code, memory layout, certificate or the provider synthesizer.
 const ca=ok(compileClient(s.boundary,request(1,0)),'client-compiled');
 const cb=ok(compileClient(s.boundary,request(2,n-1)),'client-compiled');
 for(const c of [ca,cb]){
   ok(checkClient(s.boundary,c.artifact),'client-checked');
   ok(checkCapabilityAssembly(s,p.artifact,c.artifact),'capability-assembly-checked');
   for(let h=0;h<n;h++){const run=enact(s,p.artifact,c.artifact,h);assert.equal(run.count,c.artifact.request.accept[2][2]);assert.equal(run.invocations,c.artifact.request.accept[2][2]);}
 }
 // Different observation encoding and independently emitted provider, same
 // client code and boundary. No client or provider is re-synthesized at install.
 const replacement=cyclic(n,m,{privateMode:'value'});
 assert.deepEqual(replacement.boundary,s.boundary);
 const p2=ok(synthesizeProvider(replacement),'provider-synthesized');
 assert.notDeepEqual(p2.artifact.program,p.artifact.program);
 ok(checkCapabilityAssembly(replacement,p2.artifact,cb.artifact),'capability-assembly-checked');
 for(let h=0;h<n;h++)enact(replacement,p2.artifact,cb.artifact,h);
 // Accept externally supplied code by checking it, not re-running synthesis.
 const sealed=ok(certifyProvider(s,p.artifact.program),'provider-certified');
 ok(checkProvider(s,sealed.artifact),'provider-checked');
 const changed=clone(p.artifact);changed.certificate.nodes.pop();assert.notEqual(checkProvider(s,changed).status,'provider-checked');
 const corrupt=clone(p.artifact);const r=corrupt.program.rows.find(r=>r.command?.startsWith('commit:'));r.command='commit:'+((Number(r.command.slice(7))+1)%n);
 assert.notEqual(checkProvider(s,corrupt).status,'provider-checked');
 const premature=clone(p.artifact);premature.program.rows[premature.program.start]={command:null,after:null,on:{},final:true};ok(checkProvider(s,premature),'provider-evidence-rejected');
 const late=clone(s);for(const [op,rs] of Object.entries(late.native.target.delivery))if(op.startsWith('add:'))for(const r of rs)for(const ds of r.alternatives)for(const msg of ds)if(msg.report.startsWith('delta:'))msg.delay=1;ok(synthesizeProvider(late),'no-shared-provider');
 const blind=clone(s);for(const world of [blind.native,blind.boundary.assembly])for(const rs of Object.values(world.target.delivery))for(const r of rs)r.alternatives=r.alternatives.map(ds=>ds.filter(msg=>!(msg.actor==='client'&&msg.report.startsWith('value:'))));ok(compileClient(blind.boundary,request(1,0)),'client-not-realizable-in-boundary');
 const hidden=cyclic(n,m,{revealDelta:false});
 ok(synthesizeProvider(hidden),'no-shared-provider');
 for(let d=0;d<n;d++)ok(synthesizeProvider(cyclic(n,m,{revealDelta:false,fixedDelta:d})),'provider-synthesized');
 const fast=clone(s);fast.boundary.responseBound=2;ok(synthesizeProvider(fast),'no-shared-provider');
 const forged=clone(p.artifact);for(const n of forged.certificate.nodes)n.s.budget=1000;assert.notEqual(checkProvider(s,forged).status,'provider-checked');
 const oldLaw=clone(s);oldLaw.native.worldDescription.modules.P.sample.cases.find(c=>c.outcomes).outcomes[0].patch.reg=1;assert.notEqual(checkProvider(oldLaw,p.artifact).status,'provider-checked');
 const globalDuty=clone(s);globalDuty.native.specification.completion='sure';ok(synthesizeProvider(globalDuty),'capability-unresolved');
 const badClosure=clone(s);badClosure.native.specification.accept=false;ok(synthesizeProvider(badClosure),'no-shared-provider');
 const disabled=clone(s);disabled.boundary.assembly.worldDescription.modules.E.unavailable={read:{},write:{},cases:[{when:{},disabled:true}]};disabled.boundary.assembly.worldDescription.sync.unavailable={with:[['E','unavailable']],report:'E'};disabled.boundary.assembly.target.actors[0].ports.unavailable='p:unavailable';disabled.boundary.assembly.target.delivery.unavailable=[];ok(compileClient(disabled.boundary,request(1,0)),'client-compiled');
 const impossible=clone(s);impossible.boundary.assembly.specification.invariant=false;ok(synthesizeProvider(impossible),'no-shared-provider');
 const tiny=synthesizeProvider(s,{maxBeliefs:1});ok(tiny,'capability-unresolved');
 const noTick=clone(s);noTick.native.initial[0].delivered[0]=[];ok(synthesizeProvider(noTick),'capability-unresolved');
 if(n===2){
   const cli=fileURLToPath(new URL('./cli.mjs',import.meta.url));
   const call=(command,input)=>{const r=spawnSync(process.execPath,[cli,command],{input:JSON.stringify(input),encoding:'utf8',maxBuffer:8*1024*1024});assert.equal(r.status,0,r.stderr);return JSON.parse(r.stdout);};
   ok(call('check-provider',{source:s,provider:p.artifact}),'provider-checked');
   ok(call('check-client',{boundary:s.boundary,client:cb.artifact}),'client-checked');
   ok(call('assembly-check',{source:s,provider:p.artifact,client:cb.artifact}),'capability-assembly-checked');
   const trace=enact(s,p.artifact,cb.artifact,0).trace;const run=ok(call('run',{source:s,provider:p.artifact,client:cb.artifact,trace}),'capability-run');assert.equal(run.current.status,'done');
   const malformed=clone(trace);malformed.steps[0].delivered=[[],[]];const stopped=ok(call('run',{source:s,provider:p.artifact,client:cb.artifact,trace:malformed}),'capability-run');assert.equal(stopped.current.status,'outside-open-assembly-contract');
 }
 summary.push({n,m,provider:p.controllerRows,knowledge:p.knowledgeStates,native:p.nativeStates,clients:[ca.controllerRows,cb.controllerRows],checked:p.checked.states});
}
console.log(JSON.stringify({status:'open-capabilities-conformance-passed',families:summary}));
