import assert from 'node:assert/strict';
import {add,rat,show} from '../interruptible-hybrid/source.mjs';
import {deriveTimedBoundary, checkDerivedBoundary, digest} from './residual.mjs';
import {derivePermissiveDiscipline, compileDerivedClient, checkDerivedAssembly, recheckOriginalAssembly} from './client.mjs';
const clone=structuredClone;
const request=s=>({invariant:[],goal:{modes:['settled'],predicates:[
   {a:[s?'1':'-1','1','0'],b:s?'1':'0'},{a:[s?'-1':'1','-1','0'],b:s?'-1':'0'}
]}});
const base={invariant:[],goal:{modes:['settled'],predicates:[]}};
function structuralFamily(rate,offset,privateFibres){
 const vec=x=>x.map(String), zero=['0','0','0','0'];
 const identity=(i,k)=>i===k?1:0;
 const record=b=>({rows:Array.from({length:4},(_,i)=>vec(Array.from({length:4},(_,k)=>i===1?0:identity(i,k)))),
    bias:vec([0,b,0,0])});
 const op=(from,to,reset=null,report=null)=>({from,to,require:[],reset,report});
 const race={format:'interruptible-affine-race-v0',
   plant:{initial:[0,1].flatMap(bit=>Array.from({length:privateFibres},(_,h)=>({
      mode:'travel',x:vec([-rate*bit,-1,h+1,bit])
   }))),
   modes:{
      travel:{velocity:vec([rate,0,7,0]),instantRank:2,
       edges:[{a:vec([1,0,0,0]),b:String(2*rate+offset),dwell:'0',to:'ready',reset:null,report:'available'}]},
      ready:{velocity:vec([rate,0,-2,0]),instantRank:1,edges:[]},
      settled:{velocity:zero,instantRank:0,edges:[]}},
   operations:{mark0:op(['ready'],'ready',record(0)),mark1:op(['ready'],'ready',record(1)),
      invalid:op(['settled'],'settled'),ret:op(['ready'],'settled',null,'return')}},
   target:{arm:['ret'],dispatch:['mark0','mark1','invalid'],delays:['4','5'],
      operations:{ret:['1','2'],mark0:['1/8','1/4'],mark1:['1/8','1/4'],invalid:['1/8']},
      reportRoutes:{available:['0','1/16'],return:['0']},alarmReport:null,
      orders:[['deliver','guard','fire','commit'],['guard','fire','commit','deliver']],clock:'none'},
   specification:{deadline:'8',invariant:[{a:vec([0,0,1,0]),b:'0'}],goal:{modes:['settled'],predicates:[]}}
 };
 const native={format:'timed-open-boundary/v1',race,
   addresses:{mark0:'act/a',mark1:'act/b',invalid:'act/c',ret:'act/lower'},
   host:{provider:{clock:'none',start:[['arm','ret','4'],['arm','ret','5']],reports:{return:[['finish']]}},
      client:{clock:'exact',start:[['wait']],reports:{available:[['wait'],['dispatch','mark0'],['dispatch','mark1'],['dispatch','invalid']]}}}};
 const send=JSON.stringify(['report','return',null]);
 const lower={format:'addressed-timed-handler/v1',role:'provider',initial:0,
    rows:[{act:['arm','ret','4'],on:{[send]:1}},{act:['finish'],on:{}}]};
 return {format:'derive-timed-boundary/v1',native,lower,retained:[3,1,0]};
}
const table=[];
for(const [rate,offset,privateFibres] of [[2,0,2],[3,1,3],[5,2,5]]){
 const source=structuralFamily(rate,offset,privateFibres);
 const made=deriveTimedBoundary(source),plain=deriveTimedBoundary(source,{minimize:false});
 assert.equal(made.status,'derived-timed-boundary',JSON.stringify(made));
 assert.equal(plain.status,'derived-timed-boundary',JSON.stringify(plain));
 assert.ok(made.checked.boundaryStates<made.checked.nativeStates,'no actual private-fibre reduction');
 assert.equal(plain.checked.boundaryStates,plain.checked.nativeStates);
 const {artifact}=made,B=artifact.boundary;
 assert.equal(checkDerivedBoundary(source,artifact).status,'checked-timed-residual');
 // The interface has not removed the declared invalid action. Its actual
 // irreversible commit failure is retained, and only the discipline forbids it.
 assert(B.nodes.some(n=>n.color.menu.some(a=>a[1]==='invalid')));
 assert(B.nodes.some(n=>n.arcs.some(a=>a.bad?.includes('invalid in native commit state'))));
 const permits=derivePermissiveDiscipline(B,base);
 assert.equal(permits.status,'permissive-client-discipline',JSON.stringify(permits));
 const actions=permits.rows.flat().map(x=>x.act[1]??x.act[0]);
 assert(actions.includes('mark0')&&actions.includes('mark1')&&actions.includes('wait'));
 assert(!actions.includes('invalid'));
 assert.notEqual(derivePermissiveDiscipline(B,request(true)).request,permits.request);
 const upper=[];
 for(const flip of [false,true]){
   const c=compileDerivedClient(B,request(flip)),unreduced=compileDerivedClient(plain.artifact.boundary,request(flip));
   assert.equal(c.status,'derived-client-compiled',JSON.stringify(c));
   assert.equal(unreduced.status,'derived-client-compiled',JSON.stringify(unreduced));
   assert.deepEqual(c.artifact.program,unreduced.artifact.program);
   const A=checkDerivedAssembly(source,artifact,c.artifact);
   assert.equal(A.status,'checked-derived-assembly',JSON.stringify(A));
   upper.push(c.artifact);
 }
 assert.notDeepEqual(upper[0].program,upper[1].program);
 // Independently enumerate memoryless choices at every actual callback
 // in this one-decision profile and recheck each on the original model.
 const arrival=(bit,delay)=>JSON.stringify(['report','available',show(add(rat(BigInt((2+bit)*rate+offset),BigInt(rate)),delay))]);
 const inViews=[0,1].flatMap(bit=>[arrival(bit,rat(0n)),arrival(bit,rat(1n,16n))]);
 const menu=source.native.host.client.reports.available;
 const code=choices=>({format:'addressed-timed-handler/v1',role:'client',initial:0,
   rows:[{act:['wait'],on:Object.fromEntries(inViews.map((o,i)=>[o,i+1]))},
      ...choices.map(act=>({act,on:{}}))]});
 const permittedRoot=permits.rows[0][0], choose=(i,k)=>permits.rows[permittedRoot.on[inViews[i]]].some(a=>digest(a.act)===digest(menu[k]));
 let enumeration=0;
 for(const a of menu.keys())for(const b of menu.keys())for(const c of menu.keys())for(const d of menu.keys()){
   const selected=[a,b,c,d],candidate=code(selected.map(i=>menu[i]));
   const direct=recheckOriginalAssembly(source,{request:base,program:candidate});
   assert.equal(direct.status==='timed-execution-checked',selected.every((k,i)=>choose(i,k)),JSON.stringify(direct));
   enumeration++;
 }

 // A source-preserving forgery that removes one native latency outcome.
 const missing=clone(artifact);const n=missing.boundary.nodes.find(n=>!n.color.clientWake&&n.arcs.length>1);
 assert(n);n.arcs.pop();
 assert.equal(checkDerivedBoundary(source,missing).status,'derived-boundary-evidence-rejected');
 // A forgotten coordinate can change commitment enablement. The
 // identical retained cut must have different continuation classes, not
 // union the hidden alternatives as if anything could occur everywhere.
 const hiddenEnablement=clone(source),op=hiddenEnablement.native.race.plant.operations.invalid;
 op.from=['ready'];
 const firstRoot=rat(BigInt(2*rate+offset),BigInt(rate));
 op.require=[{a:['0','0','1','0'],b:show(add(rat(3n,2n),rat(firstRoot[0]*7n,firstRoot[1])))}];
 const constrained=deriveTimedBoundary(hiddenEnablement);
 assert.equal(constrained.status,'derived-timed-boundary',JSON.stringify(constrained));
 assert(constrained.checked.boundaryStates>made.checked.boundaryStates);
 const cutArcs=constrained.artifact.boundary.nodes.flatMap(n=>n.arcs).filter(a=>a.effect.kind==='commit'&&a.effect.address==='act/c');
 assert(cutArcs.some(a=>a.bad)&&cutArcs.some(a=>!a.bad));
 const forged=clone(artifact);forged.flowEvidence[0].proof.groups.pop();
 assert.equal(checkDerivedBoundary(source,forged).status,'derived-boundary-evidence-rejected');
 const wrongView=clone(artifact);wrongView.boundary.nodes.find(n=>n.color.clientWake).color.observation='fabricated';
 assert.equal(checkDerivedBoundary(source,wrongView).status,'derived-boundary-evidence-rejected');
 // Original permit still says 'dispatch' after report, but lost timestamp
 // disambiguation means no single actual branch realizes the old assertion.
 const altered=clone(source);altered.native.host.client.clock='none';
 const refuted=recheckOriginalAssembly(altered,upper[0]);assert.equal(refuted.status,'timed-native-rejected',JSON.stringify(refuted));
 assert.match(refuted.reason,/actual addressed report branch/);
 const unclocked=deriveTimedBoundary(altered);
 assert.equal(unclocked.status,'derived-timed-boundary');
 assert.equal(compileDerivedClient(unclocked.artifact.boundary,request(false)).status,'no-client-in-derived-boundary');
 const stale=checkDerivedAssembly(altered,artifact,upper[0]);assert.equal(stale.status,'derived-boundary-evidence-rejected');
 // Retain the timely possibility AND a new late possibility. Its pending
 // service ticket is not erased even though the eventual return is unchanged.
 const late=clone(source);late.native.race.target.reportRoutes.available.push('3/2');
 const revised=deriveTimedBoundary(late);
 assert.equal(revised.status,'derived-timed-boundary',JSON.stringify(revised));
 assert(revised.artifact.boundary.nodes.some(n=>n.color.clientWake&&n.color.pending!==null));
 assert(revised.artifact.boundary.nodes.some(n=>n.color.clientWake&&n.color.pending===null&&n.color.observation!=='start'));
 const rejected=recheckOriginalAssembly(late,upper[0]);assert.equal(rejected.status,'timed-native-rejected');
 assert.equal(compileDerivedClient(revised.artifact.boundary,request(false)).status,'no-client-in-derived-boundary');
 assert.equal(compileDerivedClient(revised.artifact.boundary,base).status,'derived-client-compiled');
 // Rebind the old feasible branches to every new timestamp and let the
 // late branch try each real authority. Native rejection is not just a
 // missing-image-branch or stale-certification error.
 for(const act of menu){
   const candidate=code([menu[1],menu[1],menu[2],menu[2]]);
   const after=candidate.rows.length;
   candidate.rows[0].on[arrival(0,rat(3n,2n))]=after;
   candidate.rows[0].on[arrival(1,rat(3n,2n))]=after;
   candidate.rows.push({act,on:{}});
   const native=recheckOriginalAssembly(late,{request:request(false),program:candidate});
   assert.equal(native.status,'timed-native-rejected',JSON.stringify(native));
   assert.match(native.reason,/irrevocably|client final assertion|native commit state/);
 }

 // A missing lower branch becomes a bad native branch in the exact residual,
 // not a stronger environment assumption and not a successful early stop.
 const incomplete=clone(source);incomplete.lower.rows[0].on={};
 const removed=deriveTimedBoundary(incomplete);
 assert.equal(removed.status,'derived-timed-boundary');
 assert(removed.artifact.boundary.nodes.some(n=>n.arcs.some(a=>a.bad?.includes('lower program'))));
 assert.equal(derivePermissiveDiscipline(removed.artifact.boundary,base).status,'no-admissible-initial-client');
 assert.equal(deriveTimedBoundary(source,{budget:1}).status,'derived-timed-unresolved');
 assert.equal(digest(artifact.boundary),upper[0].boundary);
 table.push({rate,offset,privateFibres,native:made.checked.nativeStates,boundary:made.checked.boundaryStates,
    permitted:permits.rows.length,nativeComparisons:enumeration,upper:upper.map(c=>c.program.rows.length)});
}
console.log(JSON.stringify({status:'derived-timed-interface-conformance-passed',families:table}));
