import assert from 'node:assert/strict';
import {synthesizeDynamicAssembly as synth, checkIncomparableWitness} from './synthesis.mjs';
import {synthesizeEpistemicOpenAssembly as staticSynth} from '../epistemic-open-synthesis.mjs';
import {openAssemblyPlantModel,checkOpenAssembly,installOpenAssembly} from '../open-assembly.mjs';

const B=[false,true],bits=[0,1],range=n=>Array.from({length:n},(_,i)=>i), cp=structuredClone;
const ids=['A','B'], both=l=>ids.map(actor=>({actor,report:l,delay:0}));
const report=(actor,label,delay=0)=>({actor,report:label,delay});
const all=(keys,use)=>keys.reduce((xs,[p,ds])=>xs.flatMap(x=>ds.map(d=>({...x,[p]:d}))),[{}]).map(use);
const plain=(label='r',patch={})=>({when:{},outcomes:[{label,patch}]});
const outcome=(when,patch,label='r')=>({when,outcomes:[{label,patch}]});
const phase=(grants={},events=[])=>({grants,events});
function make(n,shift,{late=false,lateFresh=false,strict=false,neverSettle=false,reorder=false}={}){
 const V=range(n),conditions=[['a',V],['b',V],['who',ids]],primeKeys=[['t',bits]];
 const context=all([...conditions,...primeKeys],x=>x);
 const ks=[['valid',B],['didA',B],['didB',B]];
 const ports={A:{},B:{}},ops={},delivery={};
 const work=(a,b)=>(a+b+shift)%n;
 function row(op,reads,writes,cases,deliver){
   ops[op]={read:reads,write:writes,cases};
   delivery[op]=deliver;return op;
 }
 const timed=(raw,args)=>({raw,alternatives:[args]});
 function put(actor,name,cases,reads={},writes={}){
   const op=actor+':'+name;
   ports[actor][op]='port:'+op;
   return row(op,reads,writes,cases,[timed('r',both('issue:'+op))]);
 }
 for(const k of bits)put('A','prime:'+k,all([['phase',bits],...primeKeys],when=>
   outcome(when,when.phase===0&&when.t===k?{}:{valid:false})),{phase:'Bit',t:'Bit'},{valid:'Bool'});
 for(const actor of ids){
   const tag=actor==='A'?'didA':'didB';
   const base={phase:'Bit',who:'Who'};
   put(actor,'hold',all([['phase',bits],['who',ids]],when=>
     outcome(when,when.phase===0||strict?{valid:false}:{})),base,{valid:'Bool'});
   put(actor,'yield',all([['phase',bits],['who',ids]],when=>
     outcome(when,when.phase===1&&actor!==when.who?{[tag]:true}:{valid:false})),base,{valid:'Bool',[tag]:'Bool'});
   for(const k of V)put(actor,'apply:'+k,all([['phase',bits],...conditions],when=>
     outcome(when,when.phase===1&&actor===when.who&&work(when.a,when.b)===k?{[tag]:true}:{valid:false})),
     {...base,a:'V',b:'V'},{valid:'Bool',[tag]:'Bool'});
 }
 const sig=x=>'h'+JSON.stringify([x.a,x.b,x.who,x.t]);
 row('handoff',{a:'V',b:'V',who:'Who',t:'Bit'},{phase:'Bit'},context.map(x=>outcome(x,{phase:1},sig(x))),
   context.map(x=>{
    const common=ids.flatMap(j=>[report(j,'basis:'+x.a,late&&j==='B'?1:0),report(j,'prime:'+x.t,late&&j==='B'?1:0)]);
    return timed(sig(x),[...common,report(x.who,'basis:'+x.b,lateFresh&&x.who==='B'?1:0),...both('window')]);
   }));
 row('cycle',{didA:'Bool',didB:'Bool'},{},all(ks.slice(1),w=>
    w.didA&&w.didB?{when:w,disabled:true}:outcome(w,{})),[timed('r',both('cycle'))]);
 row('end',{didA:'Bool',didB:'Bool'},{settled:'Bool'},all(ks.slice(1),w=>
    !w.didA||!w.didB||neverSettle?{when:w,disabled:true}:outcome(w,{settled:true})),[timed('r',both('end'))]);
 // If all actors chose work but close was explicitly withheld, retaining a
 // native self-loop is worse than premature terminal success.
 row('withhold',{didA:'Bool',didB:'Bool'},{},all(ks.slice(1),w=>
    !neverSettle||!w.didA||!w.didB?{when:w,disabled:true}:outcome(w,{})),[timed('r',both('withhold'))]);
 const schema={a:'V',b:'V',t:'Bit',who:'Who',phase:'Bit',valid:'Bool',didA:'Bool',didB:'Bool',settled:'Bool'};
 const event=(op,next)=>({name:op,op,next});
 const protocol=[phase({A:1}),phase({},[event('handoff',2)]),
    phase(reorder?{A:3,B:4}:{B:4}),phase({B:5}),phase({A:5}),
    phase({},[event('cycle',2),event('end',6),event('withhold',5)]),phase()];
 return {
    kind:'open-controller-assembly',worldDescription:{semantics:'support',sorts:{V,Bit:bits,Bool:B,Who:ids},
       cells:schema,modules:{N:ops},bind:{N:Object.fromEntries(Object.keys(schema).map(x=>[x,x]))},
       sync:Object.fromEntries(Object.keys(ops).map(k=>[k,{with:[['N',k]],report:'N'}]))},
    initial:context.map(x=>({x:{...x,phase:0,valid:true,didA:false,didB:false,settled:false},
        delivered:[['basis:'+x.a,'prime:'+x.t,'start'],['start']]})),
    target:{actors:ids.map(id=>({id,ports:ports[id]})),protocol:{start:0,rows:protocol},delivery},
    specification:{invariant:['field','valid','bool'],accept:['field','settled','bool'],completion:'sure'}
 };
}
const commands=s=>Object.fromEntries(Object.entries(s.image.actors).map(([a,v])=>[a,v.rows.flatMap(x=>x.command===null?[]:[x.command])]));
function run(job,res,record,order,expect='done'){
 const m=installOpenAssembly(job,res.image);assert.equal(m.status,'ready',JSON.stringify(m));
 assert.equal(m.initialize(record.delivered).status,'open');
 const prime=m.begin('grant','A');assert.equal(prime.address,'port:A:prime:'+record.x.t);
 const same=l=>[[l],[l]];
 assert.equal(m.receive(same('issue:A:prime:'+record.x.t)).status,'open');
 assert.equal(m.begin('event','handoff').status,'awaiting-event-delivery');
 const words=ids.map(a=>['basis:'+record.x.a,'prime:'+record.x.t,...(a===record.x.who?['basis:'+record.x.b]:[]),'window']);
 assert.equal(m.receive(words).status,'open');
 for(const actor of order){
   const {address}=m.begin('grant',actor);
   assert(address.startsWith('port:'+actor+':'+(record.x.who===actor?'apply:':'yield')),address);
   const cut=m.receive(same('issue:'+address.slice(5)));assert.equal(cut.status,'open');
 }
 assert.equal(m.begin('event','end').status,'awaiting-event-delivery');
 const end=m.receive(same('end'));assert.equal(end.status,expect,JSON.stringify(end));
 return end;
}
function ownWord(ds,move,actor){return JSON.stringify([move?.actor===actor?move.op:null,ds[actor]]);}

// Direct local strategy consistency at a necessarily reachable native
// grant: no hierarchy, rank, quotient, or supplied controller grammar.
function noSafeFirstB(job,lateFresh=false){
 const m=openAssemblyPlantModel(job), actor=1;
 const m0=m.initial.filter(c=>c.x.who==='B'&&c.x.t===0&&(lateFresh?c.x.a===0:c.x.b===0));
 const rows=[];
 for(const c of m0){
   const a=m.menu(c).find(q=>q.actor===0&&q.op==='A:prime:0');
   const A=m.step(c,a).edges[0];
   const b=m.menu(A.to).find(q=>q.kind==='event'&&q.op==='handoff');
   const W=m.step(A.to,b).edges[0],
         key=[ownWord(c.initial,null,actor),ownWord(A.delivered,a,actor),ownWord(W.delivered,b,actor)];
   rows.push({key:JSON.stringify(key),state:W.to});
 }
 assert.equal(new Set(rows.map(r=>r.key)).size,1);
 const ops=m.menu(rows[0].state).filter(q=>q.actor===1);
 const outcomes=ops.map(q=>rows.every(r=>{
   const x=m.step(r.state,q);
   return x.edges?.length>0&&x.edges.every(e=>m.invariant(e.to.x));
 }));
 // B:hold is safe but proves no progress by itself and can't cure knowing
 // a via the next cut. Therefore this helper only refutes first-choice work;
 // it does not claim no policy in the repeating late instance.
 return {safe:ops.filter((_,i)=>outcomes[i]).map(q=>q.op),tested:ops.length};
}
const reportAlph=job=>{
 const s=ids.map(()=>new Set());
 job.initial.forEach(p=>p.delivered.forEach((xs,i)=>xs.forEach(x=>s[i].add(x))));
 for(const rs of Object.values(job.target.delivery))for(const r of rs)for(const alt of r.alternatives)for(const x of alt)
   s[ids.indexOf(x.actor)].add(x.report);
 return s.map(a=>[...a].sort());
};
const checked=[];
for(const [n,shift,reorder] of [[2,0,true],[2,1,false],[3,0,true]]){
 const source=make(n,shift,{reorder}),a=synth(source);
 assert.equal(a.status,'dynamic-open-assembly-synthesized',JSON.stringify(a));
 assert.equal(checkOpenAssembly(source,a.image).status,'verified-open-assembly');
 assert.equal(a.checked.maxSteps,5);assert.equal(a.summary.initialKnowledgeRank,5);
 assert(a.summary.handoffs.some(h=>h[0]==='A'&&h[1]==='B'),JSON.stringify(a.summary));
 assert.equal(staticSynth(source).status,'outside-framed-hierarchy');
 for(const w of source.initial)for(const order of reorder?[ids,ids.slice().reverse()]:[ids.slice().reverse()])
    run(source,a,w,order);
 for(const op of Object.values(commands(a)).flat())assert(!op.endsWith(':hold'));

 const delayed=make(n,shift,{late:true,reorder});
 assert.deepEqual(reportAlph(source),reportAlph(delayed));
 const b=synth(delayed);
 assert.equal(b.status,'outside-dynamic-hierarchy',JSON.stringify(b));
 assert.equal(b.realizabilityUndecided,true);
 assert.equal(checkIncomparableWitness(delayed,b.witness).status,'checked-native-incomparability');
 const forged=cp(b.witness);forged.at(-1).left.branch=999;
 assert.equal(checkIncomparableWitness(delayed,forged).status,'incomparability-evidence-rejected');
 assert.notEqual(checkOpenAssembly(delayed,a.image).status,'verified-open-assembly');
 assert.deepEqual(noSafeFirstB(delayed).safe,['B:hold']);
 const deferral=cp(a.image);
 Object.values(deferral.actors).forEach(ar=>ar.rows.forEach((row,i)=>{
   if(row.command?.includes(':apply:')||row.command?.endsWith(':yield')){
       row.command=row.command.split(':')[0]+':hold';
       row.on['cycle']=i;
   }
 }));
 assert.notEqual(checkOpenAssembly(source,deferral).status,'verified-open-assembly');
 // Delay only B's new value, not its catch-up. At the grant both
 // histories are still nested, but no safe forced B response exists
 // under the strict native law; latency did not remove an address.
 const timelyStrict=make(n,shift,{strict:true,reorder});
 const slowStrict=make(n,shift,{strict:true,lateFresh:true,reorder});
 assert.deepEqual(reportAlph(timelyStrict),reportAlph(slowStrict));
 const p=synth(timelyStrict), u=synth(slowStrict);
 assert.equal(p.status,'dynamic-open-assembly-synthesized',JSON.stringify(p));
 assert.deepEqual(noSafeFirstB(slowStrict,true).safe,[]);
 assert.equal(u.status,'no-policy-in-native-dynamic-hierarchy',JSON.stringify(u));
 assert.notEqual(checkOpenAssembly(slowStrict,p.image).status,'verified-open-assembly');

 const stalled=make(n,shift,{neverSettle:true,reorder}),c=synth(stalled);
 assert.equal(c.status,'no-policy-in-native-dynamic-hierarchy',JSON.stringify(c));
 const hardcap=synth(source,{maxControllerRows:1});
 assert.equal(hardcap.status,'dynamic-open-synthesis-unresolved');assert.match(hardcap.reason,/row cap/);
 const softcap=synth(source,{maxWitnessProducts:1});
 assert.equal(softcap.status,'dynamic-open-synthesis-unresolved');
 const silent=cp(source);
 silent.target.delivery.handoff[0].alternatives[0]=[];
 assert.equal(synth(silent).status,'outside-native-dynamic-profile');
 checked.push({n,shift,reorder,...a.summary,incomparabilityCut:b.witness.length-1,nativeDecisionAlternatives:noSafeFirstB(delayed).tested});
}
console.log(JSON.stringify({status:'dynamic-epistemic-assembly-conformance-passed',checked}));
