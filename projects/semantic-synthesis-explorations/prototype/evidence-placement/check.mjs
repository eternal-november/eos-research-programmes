import assert from 'node:assert/strict';
import {show,rat as Q} from '../interruptible-hybrid/source.mjs';
import {FORMAT as TAPE} from '../temporal-obligations/native-tape.mjs';
import {FORMAT,PROGRAM,lawContext} from './source.mjs';
import {placeEvidence} from './placement.mjs';
import {checkOriginalPlacement,checkPlacement,compareOriginalPlacement,runPlacement} from './original.mjs';
import {proposeRegionEvidence} from './law-evidence.mjs';

const p=(n,d=1)=>show(Q(BigInt(n),BigInt(d)));
const call=x=>['dispatch',x],head=a=>a.program.rows[a.program.initial];
const ref=parameter=>({parameter});
function family(k,{late=false,relaxed=false,blockedRecovery=false}={}){
 const x=['1','0','0','0'],y=['0','1','0','0'],z=['0','0','1','0'];
 const neg=a=>a.map(n=>n==='0'?'0':'-'+n);
 const identity=['1','0','0','0'].map((_,i)=>Array.from({length:4},(_,j)=>i===j?'1':'0'));
 const seed={rows:Array.from({length:4},()=>Array(4).fill('0')),bias:[ref('q'),ref('r'),p(k),ref('spare')]};
 const reserve=v=>({rows:identity.map((r,i)=>i===2?r.map(()=> '0'):r),bias:['0','0',p(v),'0']});
 const arc=(a,b,to,report=null,reset=null)=>({a,b,dwell:'0',to,reset,report});
 const mode=(instantRank,...edges)=>({velocity:['0','0','0','0'],instantRank,edges});
 const split=(axis,n0,n1,l0=null,l1=null)=>[arc(neg(axis),p(-k,2),n0,l0),arc(axis,p(k,2),n1,l1)];
 const modes={seed:mode(4,arc(['0','0','0','0'],'0','warmX',null,seed)),
    warmX:mode(3,...split(x,'warm0','warm1')),warm0:mode(2,...split(y,'warm00','warm01')),
    warm1:mode(2,...split(y,'warm10','warm11')),
    ...Object.fromEntries(['warm00','warm01','warm10','warm11','coldL','coldH','done','parked'].map(m=>[m,mode(0)])),
    diagnoseX:mode(3,...split(x,'diagnose0','diagnose1')),
    diagnose0:mode(2,...split(y,'coldL','coldH','indicationL','indicationH')),
    diagnose1:mode(2,...split(y,'coldH','coldL','indicationH','indicationL'))};
 const warm=['warm00','warm01','warm10','warm11'];
 const op=(from,to,report,reset=null,require=[])=>({from,to,report,reset,require});
 const charge=[{a:z,b:p(k)}];
 const work={
    low:op(['warm00','warm11','coldL'],'done','finished',null,charge),
    high:op(['warm01','warm10','coldH'],'done','finished',null,charge),
    park:op(warm,'parked','finished'),
    decoy:op(warm,'diagnoseX',null,reserve(0),charge),
    probe:op(warm,'diagnoseX',null,reserve(0),charge),
    repairL:op(['coldL'],'warm00','recovered',reserve(k)),
    repairH:op(['coldH'],'warm01','recovered',reserve(k))};
 const any=['low','high','park','decoy','probe','repairL','repairH'];
 const lag=late?p(2*k):'0',repairs=(blockedRecovery?['low','high']:['low','high','repairL','repairH']).map(call);
 const race={format:'interruptible-affine-race-v0',plant:{initial:[{mode:'seed',x:['0','0',p(k),'0']}],modes,operations:work},
   target:{arm:[],dispatch:any,delays:[],operations:Object.fromEntries(any.map(a=>[a,[p((a==='decoy'?3:1)*k)]])),
      reportRoutes:{indicationL:[lag],indicationH:[lag],recovered:['0'],finished:['0']},
      alarmReport:null,orders:[['guard','fire','commit','deliver']],clock:'none'},
   specification:{deadline:p(4*k),invariant:[{a:z,b:'0'}],goal:{modes:relaxed?['done','parked']:['done'],predicates:[]}}};
 const lower={format:PROGRAM,role:'provider',initial:0,rows:[
   {act:['wait'],on:{[JSON.stringify(['report','finished',null])]:1}},{act:['finish'],on:{}}]};
 const axes={q:[0,k],r:[0,k],spare:[0,k]};
 const admitted=[['zero',0,0,0],['zeroPlus',0,0,k],['left',0,k,0],['right',k,0,0],
    ['both',k,k,0],['bothPlus',k,k,k]].map(([id,q,r,spare])=>({id,values:{q,r,spare}}));
 const offers=[['qOnly',['q']],['rOnly',['r']],['spareOnly',['spare']],['qSpare',['q','spare']],['rSpare',['r','spare']],
   ['joint',['q','r']],['all',['q','r','spare']]].map(([id,axes])=>({id,axes,producer:'SourceAuthority',revision:'Certificates1'}));
 const job={kind:FORMAT,subject:{id:'AuthoredSubject',entry:'EntryA',revision:'Native1'},domain:{axes,admitted},
   profile:{format:TAPE,profile:'addressed',native:{format:'timed-open-boundary/v1',race,
      addresses:Object.fromEntries(any.map(a=>[a,'native:'+a])),host:{
         provider:{clock:'none',start:[['wait']],reports:{finished:[['finish']]}},
         client:{clock:'none',start:['low','high','park','decoy','probe'].map(call),
            reports:{indicationL:repairs,indicationH:repairs,recovered:['low','high'].map(call)}}}},lower,
      clauses:['probe','decoy'].map(op=>({id:op+'Recovery',trigger:{kind:'commit',op},response:{kind:'commit'},
          window:[p(k),p(2*k)],whilePending:[{a:z,b:'0'}]}))},
   diagnostics:['decoy','probe'],offers,records:[]};
 const record=(id,box,phase='before-native',producer='SourceAuthority')=>({id,offer:'joint',producer,
    revision:'Certificates1',context:lawContext(job),phase,box});
 job.records=[record('genuine',{q:[k,k],r:[k,k]}),
   record('narrowQOnly',{q:[k,k],r:[0,k]}),record('notYet',{q:[k,k],r:[k,k]},'after-native'),
   record('differentProducer',{q:[k,k],r:[k,k]},'before-native','UnqualifiedAuthority')];
 return job;
}
function proof(job,ticket,id){
 const b=proposeRegionEvidence(job,ticket,id);
 assert.equal(b.status,'scope-proof-proposed',JSON.stringify(b));return b.proof;
}
function bothChannels(k){
 const j=family(k),B=j.profile.native,R=B.race,M=R.plant.modes,ops=R.plant.operations;
 // Restore the same physical class, but with different authorized repair
 // implementations for two persistent service-law bindings. No raw packet
 // reports that binding; it still reports the physical low/high class.
 for(const [s,work] of [['L','low'],['H','high']]){
    const old='repair'+s,alt='alternate'+s,ready='restored'+s;
    M[ready]={velocity:['0','0','0','0'],instantRank:0,edges:[]};
    ops[work].from=[ready];ops[old].to=ready;
    ops[alt]={...ops[old],require:[{a:['0','0','0','1'],b:p(k,2)}]};
    ops[old].require=[{a:['0','0','0','-1'],b:p(-k,2)}];
    R.target.dispatch.push(alt);R.target.operations[alt]=[p(k)];
    B.addresses[alt]='native:'+alt;
    for(const label of ['indicationL','indicationH'])B.host.client.reports[label]=[...B.host.client.reports[label],call(alt)];
 }
 j.records=[{id:'spareQualified',offer:'spareOnly',producer:'SourceAuthority',revision:'Certificates1',
    context:lawContext(j),phase:'before-native',box:{spare:[0,0]}}];
 return j;
}
const metrics=[];
for(const k of [1,2,3]){
 const early=family(k),runtime=placeEvidence(early);
 assert.equal(runtime.status,'placement-compiled',JSON.stringify(runtime).slice(0,3200));
 assert.equal(runtime.method,'native-diagnostic');
 assert.deepEqual(head(runtime.artifact).act,call('probe'),'slow alternative diagnostic cannot serve the actual deadline');
 assert.equal(compareOriginalPlacement(early).winning,true);
 assert.equal(checkPlacement(early,runtime.artifact).status,'original-placement-verified');
 const native=runPlacement(early,runtime.artifact,'left');
 assert.equal(native.status,'native-placement-completed');
 assert.deepEqual(native.trace.filter(e=>e.kind==='commit').map(e=>[e.op,e.at]),
    [['probe',p(k)],['repairH',p(2*k)],['high',p(3*k)]]);
 const impossibleRepair=family(k,{blockedRecovery:true});
 assert.equal(placeEvidence(impossibleRepair).status,'compile-evidence-demand');
 const late=family(k,{late:true}),need=placeEvidence(late);
 assert.equal(need.status,'compile-evidence-demand',JSON.stringify(need).slice(0,2000));
 assert.equal(need.nativeCannotMeetSpecification,true);
 assert.equal(compareOriginalPlacement(late).winning,false);
 assert.deepEqual(need.queries.map(x=>x.axes),[['q','r'],['q','r','spare']]);
 for(const model of late.domain.admitted)assert.equal(compareOriginalPlacement(late,{models:[model.id]}).winning,true);
 assert.ok(need.conflicts.every(C=>C.length===2));
 const mixed=bothChannels(k),needMixed=placeEvidence(mixed);
 assert.equal(needMixed.status,'compile-evidence-demand',JSON.stringify(needMixed).slice(0,1600));
 assert.equal(needMixed.queries[0].id,'spareOnly');
 const mixedProof=proof(mixed,needMixed.queries[0],'spareQualified');
 const joint=placeEvidence(mixed,{evidence:mixedProof});
 assert.equal(joint.method,'qualified-compile-scope-plus-native-diagnostic',JSON.stringify(joint).slice(0,1600));
 assert.deepEqual(head(joint.artifact).act,call('probe'));
 assert.deepEqual(joint.scope,['zero','left','right','both']);
 assert.equal(compareOriginalPlacement(mixed,{evidence:mixedProof}).winning,true);
 assert.equal(compareOriginalPlacement(mixed).winning,false);
 assert.equal(checkPlacement(mixed,joint.artifact).status,'original-placement-verified');
 const pair=need.conflicts[0];
 assert.equal(compareOriginalPlacement(late,{models:pair}).winning,false);
 const cert=proof(late,need.queries[0],'genuine'),special=placeEvidence(late,{evidence:cert});
 assert.equal(special.status,'placement-compiled',JSON.stringify(special).slice(0,2000));
 assert.equal(special.method,'qualified-compile-scope');
 assert.deepEqual(special.scope,['both','bothPlus'],'independent jointly admitted nuisance variants retained');
 assert.deepEqual(head(special.artifact).act,call('low'));
 assert.equal(compareOriginalPlacement(late,{evidence:cert}).winning,true);
 assert.equal(checkOriginalPlacement(late,special.artifact.program).status,'original-native-placement-rejected');
 assert.equal(runPlacement(late,special.artifact,'left').status,'refused-before-native-dispatch');
 assert.equal(runPlacement(late,special.artifact,'bothPlus').status,'native-placement-completed');
 const stale=checkOriginalPlacement(late,runtime.artifact.program);
 assert.ok(stale.status.includes('rejected'),'same indicator values arriving later do not preserve the old effectful policy');
 const coarse=proof(late,need.queries[0],'narrowQOnly');
 assert.equal(placeEvidence(late,{evidence:coarse}).status,'compile-evidence-demand');
 assert.equal(compareOriginalPlacement(late,{evidence:coarse}).winning,false);
 assert.equal(placeEvidence(late,{evidence:{...cert,record:'notYet'}}).status,'premature-law-evidence');
 assert.equal(placeEvidence(late,{evidence:{...cert,record:'differentProducer'}}).status,'unqualified-law-evidence');
 const other=structuredClone(late);other.subject.entry='EntryB';
 assert.equal(placeEvidence(other,{evidence:cert}).status,'unqualified-law-evidence');
 const forged=structuredClone(cert);forged.exclude[0].weights.fill('0');
 assert.equal(placeEvidence(late,{evidence:forged}).status,'invalid-law-evidence-proof');
 const missing=structuredClone(cert);missing.exclude.pop();
 assert.equal(placeEvidence(late,{evidence:missing}).status,'incomplete-law-evidence-proof');
 const relaxed=family(k,{late:true,relaxed:true}),quiet=placeEvidence(relaxed);
 assert.equal(quiet.method,'no-new-evidence');
 assert.deepEqual(head(quiet.artifact).act,call('park'));
 // Equal unary marginals of genuinely different joint source restrictions.
 const L=structuredClone(late),H=structuredClone(late);
 L.domain.admitted=L.domain.admitted.filter(({values})=>values.q===values.r&&values.spare===0);
 H.domain.admitted=H.domain.admitted.filter(({values})=>values.q!==values.r);
 for(const key of ['q','r','spare'])assert.deepEqual([...new Set(L.domain.admitted.map(a=>a.values[key]))].sort(),
    [...new Set(H.domain.admitted.map(a=>a.values[key]))].sort());
 assert.deepEqual(head(placeEvidence(L).artifact).act,call('low'));
 assert.deepEqual(head(placeEvidence(H).artifact).act,call('high'));
 metrics.push({scale:k,originalNativeWorlds:runtime.scope.length,conflicts:need.conflicts.length,
   demands:need.queries.map(x=>x.id),qualified:special.scope,activeTrace:native.trace.filter(e=>e.kind==='commit')});
}
assert.equal(placeEvidence(family(1),{budget:1}).status,'feedback-analysis-unresolved');
assert.equal(placeEvidence(family(1),{checkBudget:1}).status,'placement-candidate-not-certified');
console.log(JSON.stringify({status:'evidence-placement-conformance-passed',metrics}));
