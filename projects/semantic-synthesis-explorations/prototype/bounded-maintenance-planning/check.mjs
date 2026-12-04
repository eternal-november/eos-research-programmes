import assert from 'node:assert/strict';
import {rat,parse,mul,show} from '../interruptible-hybrid/source.mjs';
import {FORMAT,PROGRAM} from './product.mjs';
import {compileMaintenance,checkMaintenance,runMaintenance} from './compiler.mjs';
import {checkMaintenanceImage,directPolicies} from './direct.mjs';
const cp=structuredClone;
const all=['wait','inspect','repair','move'];
const rule=(grants=all,delays=['0'],owner='client')=>({owner,delays,grants});
const fixed={matrix:[['0','0'],['0','0']],bias:['0','1']};
const mode=(v,rank,edges=[])=>({velocity:[v,'0'],rank,edges});
const edge=(to,report,b='0',row=['0','0'])=>({guard:{a:row,b},to,reset:null,report});
const op=(to,reset,report)=>({require:[],to,reset,report});
const caseNames=(names,make)=>Object.fromEntries(names.map(n=>[n,make(n)]));
const service=(latencies,cases)=>({latencies,cases});
function structural(n,scale,moves=['9/4']){
 const k=x=>show(mul(parse(String(x)),rat(BigInt(scale))));
 const part=(v0,v1,limit,advance=null)=>{
   const modes={cool:mode(k(v0),1),hot:mode(k(v1),2,advance?[advance]:[]),settled:mode(k('1/2'),0)};
   return {width:2,modes,invariant:[{a:['-1','0'],b:k('-'+limit)}],reports:{fixed:rule(all)},service:{
     inspect:service(['1/2'],{}),repair:service(['1/4'],caseNames(Object.keys(modes).filter(q=>q!=='settled'),()=>op('settled',fixed,'fixed')))}};
 };
 const A=part('1/2','1','6'),heat={matrix:[['1','0'],['0','1']],bias:[k('1/4'),'0']};
 A.modes.testCool=mode(k('1/2'),3,[edge('cool','low')]);
 A.modes.testHot=mode(k('1'),3,[edge('hot','high')]);
 A.reports.low=rule(['move','repair','wait'],['1/2']);A.reports.high=rule(['move','repair','wait'],['1/2']);
 A.service.inspect=service(['1/2'],{cool:op('testCool',heat,null),hot:op('testHot',heat,null)});
 A.service.repair.latencies=['3/2'];A.reports.fixed=rule(['move','wait']);
 const B=part('1/2','1','59/8',edge('fast','warning',k('25/4'),['1','0']));
 B.modes.fast=mode(k('3/2'),1);
 B.reports.warning=rule(all,['1/16']);
 B.service.repair.cases.fast=op('settled',{...fixed,bias:[k('1'),'1']},'fixed');
 const components={A,B},stations=['A','B'],legs=[moves],last=n===2?'B':'C';
 if(n===3){
    components.C=part('1/2','1','67/8');
    components.C.service.repair.latencies=['1/2'];
    stations.push('C');legs.push(['1']);
 }
 components[last].reports.fixed=rule([],['0'],'provider');
 const state=(mode,v)=>({mode,x:[k(v),'0']});
 const Ahot={A:state('hot','3'),B:state('cool','0')},Bhot={A:state('cool','0'),B:state('hot','13/4')};
 if(n===3){Ahot.C=state('hot','2');Bhot.C=state('cool','0');}
 return {format:FORMAT,components,route:{stations,legs},initial:[Ahot,Bhot],target:{clock:'none',
   orders:[['guard','commit','deliver'],['deliver','guard','commit']],start:all,arrival:rule(n===2&&moves.length>1?['repair']:all),
   ports:{inspect:'shared/inspection',repair:'shared/service',move:'shared/next-leg'}},
   mission:{deadline:'8',goals:[{component:last,a:['0','1'],b:'1'}]}};
}
const table=[];
for(const [n,scale,travel] of [[2,1,['9/4']],[2,2,['15/8','9/4']],[3,1,['9/4']]]){
 const s=structural(n,scale,travel),got=compileMaintenance(s),native=directPolicies(s);
 assert.equal(got.status,'maintenance-compiled',JSON.stringify(got));
 assert.equal(native.status,'direct-maintenance-comparison',JSON.stringify(native));assert(native.winning);
 assert.equal(checkMaintenance(s,got.artifact).status,'native-maintenance-verified');
 const actions=got.artifact.program.rows.map(r=>r.act[1]??r.act[0]);for(const a of ['inspect','repair','move'])assert(actions.includes(a));
 const traces=[];
 for(const branch of [0,1])for(const leg of travel.keys()){
   const r=runMaintenance(s,got.artifact,{schedule:[branch,leg]});
   assert.equal(r.status,'native-maintenance-completed',JSON.stringify(r));
   assert.equal(r.trace.filter(e=>e.kind==='commit'&&e.op==='move').length,n-1);
   assert(r.trace.some(e=>e.kind==='deliver'&&e.label===('A.'+(branch===0?'high':'low'))));
   if(branch===1){
      const occupied=travel[leg]==='15/8'?'repair':'move';
      assert(r.trace.some(e=>e.kind==='guard'&&e.component==='B'&&e.occupied===occupied));
      assert(r.trace.some(e=>e.kind==='deliver'&&e.label==='B.warning'&&e.occupied===occupied));
      if(occupied==='repair'){
        // Dispatch at 23/8 in mode hot, guard at 3, commit at 25/8 in
        // mode fast: it uses the changed nonzero original reset.
        assert(r.trace.some(e=>e.kind==='commit'&&e.component==='B'&&e.at==='25/8'));
        assert.equal(r.final.B[0],show(mul(rat(55n,16n),rat(BigInt(scale)))));
      }
      assert(!r.trace.some(e=>e.kind==='commit'&&e.op==='repair'&&e.component==='A'));
   }
   if(branch===0&&n===3)assert(!r.trace.some(e=>e.kind==='commit'&&e.op==='repair'&&e.component==='B'));
   traces.push(r.trace);
 }
 const joint=cp(s);joint.initial.push({...joint.initial[0],B:joint.initial[1].B});
 assert.equal(compileMaintenance(joint).status,'no-sure-maintenance-policy-in-exact-profile');
 const delta=directPolicies(joint);assert.equal(delta.status,'direct-maintenance-comparison');assert.equal(delta.winning,false);
 const replay=checkMaintenanceImage(joint,got.artifact.program);
 assert.equal(replay.status,'native-maintenance-rejected');
 // Same physical topology and actual payloads, but inspection arrives
 // too late to act on the information without losing portfolio safety.
 const delayed=cp(s);
 delayed.components.A.reports.low.delays=['7/8'];delayed.components.A.reports.high.delays=['7/8'];
 const miss=checkMaintenanceImage(delayed,got.artifact.program);
 assert.equal(miss.status,'native-maintenance-rejected',JSON.stringify(miss));
 assert.match(miss.reason,/portfolio invariant/);
 assert.equal(compileMaintenance(delayed).status,'no-sure-maintenance-policy-in-exact-profile');
 assert.equal(directPolicies(delayed).winning,false);
 // Remove the discriminating report, not any physical dynamics.
 const blind=cp(s);blind.components.A.modes.testHot.edges[0].report='low';
 assert.equal(compileMaintenance(blind).status,'no-sure-maintenance-policy-in-exact-profile');
 assert.equal(directPolicies(blind).winning,false);
 // The isolated urgent repairs are each feasible under their original
 // local laws. That is not a joint service schedule.
 for(const name of ['A','B']){
   const solo=cp(s),c=solo.components[name];c.reports.fixed=rule([],['0'],'provider');
   solo.components={[name]:c};solo.route={stations:[name],legs:[]};
   solo.initial=[{[name]:s.initial[name==='A'?0:1][name]}];
   solo.mission.goals=[{component:name,a:['0','1'],b:'1'}];
   assert.equal(directPolicies(solo).winning,true);
   assert.equal(compileMaintenance(solo).status,'maintenance-compiled');
 }
 const forced=cp(got.artifact.program);
 forced.rows[forced.initial].act=['dispatch','repair'];
 // A repair does work at A. Give a real branch to leave next, so failure
 // is not a missing branch from the mutation.
 const choice=JSON.stringify(['report','A.fixed',null]);
 const arrival=JSON.stringify(['report','arrival',null]),warning=JSON.stringify(['report','B.warning',null]);
 const cont=forced.rows.length;
 forced.rows[0].on[choice]=cont;
 forced.rows.push({act:['dispatch','move'],on:{[warning]:cont+1,[arrival]:cont+2}},
   {act:['wait'],on:{[arrival]:cont+2}},{act:['dispatch','repair'],on:{}});
 const blocked=checkMaintenanceImage(s,forced);
 assert.equal(blocked.status,'native-maintenance-rejected');
 assert(blocked.trace.some(e=>e.kind==='commit'&&e.component==='A'&&e.op==='repair'));
 assert(blocked.trace.some(e=>e.kind==='safety'&&e.component==='B'));
 assert.equal(compileMaintenance(s,{budget:1}).status,'maintenance-unresolved');
 table.push({components:n,scale,travelSupport:travel.length,beliefs:got.beliefs,productModes:got.productModes,
   nativePrefixes:got.prefixes,oracleTrials:native.trials,replays:traces.length,allUrgent:delta.winning});
}
console.log(JSON.stringify({status:'bounded-maintenance-conformance-passed',families:table}));
