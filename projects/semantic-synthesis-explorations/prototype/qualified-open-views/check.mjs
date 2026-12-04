import assert from 'node:assert/strict';
import {parse,show,rat,add,mul,sub,zero} from '../interruptible-hybrid/source.mjs';
import {one,PROGRAM,digest} from '../stochastic-interruptible-interaction/law.mjs';
import {compileStochasticRace,runStochasticRace} from '../stochastic-interruptible-interaction/synthesis.mjs';
import {SOURCE as QUANT, originalJob} from '../quantitative-timed-interfaces/boundary.mjs';
import {recheckQuantitativeOriginal} from '../quantitative-timed-interfaces/client.mjs';
import {proposeCoupling,checkCoupling} from './couple.mjs';
import {SOURCE,face,deriveOpenViewBoundary,checkViewEvidence,compileOpenViewClient,checkOpenViewAssembly,runOpenViewAssembly} from './views.mjs';

const cp=structuredClone, inert=()=>{}, bits=[0,1], q=(n,d=1)=>rat(BigInt(n),BigInt(d));
const showQ=(n,d=1)=>show(q(n,d));
const sum=xs=>xs.reduce(add,zero), range=n=>Array.from({length:n},(_,i)=>i);
const tuples=(k,total)=>k===1?[[total]]:range(total+1).flatMap(w=>tuples(k-1,total-w).map(r=>[w,...r]));
// Independent integral marginal oracle over every nonempty 2x3 support.
// Network matrix integrality gives integral vertices after scaling margins
// to integers; two different feasible points imply two different vertices.
let structural=0;
const weights=[];
for(let mask=1;mask<64;mask++){
 const edges=range(6).filter(j=>mask>>j&1).map(j=>[Math.floor(j/3),j%3]);
 const integral=tuples(edges.length,3).map(u=>{
   const a=[0,0],b=[0,0,0];edges.forEach(([i,j],k)=>{a[i]+=u[k];b[j]+=u[k];});
   return JSON.stringify([a,b]);
 });
 for(const l of tuples(2,3))for(const r of tuples(3,3)){
   const matches=integral.filter(s=>s===JSON.stringify([l,r])).length;
   const L=l.map(x=>showQ(x,3)),R=r.map(x=>showQ(x,3)),proof=proposeCoupling(L,R,edges,inert);
   const expected=matches===0?'incompatible':matches===1?'unique':'ambiguous';
   assert.equal(checkCoupling(L,R,edges,proof,inert).kind,expected);
   structural++;
 }
}
// Declared K_2,2 cycle, all marginal cells positive: the last right node
// consumes all of the first left budget, so two cycle edges are forced zero.
const C=[[0,0],[0,1],[1,0],[1,1],[0,2]], L=['1/2','1/2'], R=['1/4','1/4','1/2'];
const unique=proposeCoupling(L,R,C,inert);
assert.deepEqual(checkCoupling(L,R,C,unique,inert).mass,['0','0','1/4','1/4','1/2']);
const incomplete=cp(unique);incomplete.zeroCuts.pop();
assert.throws(()=>checkCoupling(L,R,C,incomplete,inert),/uncertified zero/);
const falseCut=cp(unique);falseCut.zeroCuts[0].vertices=[];
assert.throws(()=>checkCoupling(L,R,C,falseCut,inert),/does not separate endpoints/);

// Same authored guarded/cancellation structure as #1528. Only the
// authorized conditional incidence and coefficient profile vary here.
const labels=['cueEarly','cueLate','cueTail'];
const delays=['1/8','5/8','3/4'];
const reset=(row,offset)=>({rows:[['1','0','0'],['0','1','0'],row.map(String)],bias:['0','0',String(offset)]});
const latch=(b,k)=>({rows:[['1','0','0'],['0','0','0'],['0','0','1']],bias:['0',String(b),String(k)]});
const family=(rate,offset,shape,info,carry)=>{
 const square=[[0,0],[0,1],[1,0],[1,1]];
 const idx=shape==='forest'?[[0,0],[0,1],[1,1]]:shape==='forced'?[...square,[0,2]]:square;
 const timingCells=shape==='forced'?[0,1,2]:bits;
 const f=([to,d])=>shape==='forest'?
   (d===0?info:to===0?sub(q(1,2),info):q(1,2)):
   shape==='forced'?(d===2?q(1,2):to===0?zero:q(1,4)):
   mul(q(1,2),to===d?info:sub(one,info));
 const operation=(row,offset)=>({from:['Ready0','Ready1'],require:[],to:'Done',reset:reset(row,offset),report:'done'});
 const guard=(b,to,report,reset=null)=>({a:['1','0','0'],b:String(b),dwell:'0',to,report,reset});
 const mode=(rank,edges=[],speed=rate)=>({velocity:[String(speed),'0','0'],instantRank:rank,edges});
 const modes={
    Entry:mode(3,idx.map(([b,d])=>guard(rate+offset,'Signal'+b,labels[d]))),
    ...Object.fromEntries(bits.map(b=>['Signal'+b,mode(2,bits.map(t=>guard(4*rate,'Ready'+t,'gate',latch(t,-1))))])),
    Done:mode(0,[],0), Ready0:mode(1),Ready1:mode(1)
 };
 const native={format:'timed-open-boundary/v1',
   addresses:{primary:'shared/primary',alternate:'shared/alternate'},
   host:{provider:{clock:'none',start:[['wait']],reports:{done:[['finish']]}},
      client:{clock:'exact',start:[['arm','primary','3'],['wait']],
         reports:{cueEarly:[['wait'],['cancel']],cueLate:[['wait'],['cancel']],...(shape==='forced'?{cueTail:[['wait'],['cancel']]}:{}),
                  gate:[['wait'],['dispatch','alternate']]}}},
   race:{format:'interruptible-affine-race-v0',
     plant:{initial:[{mode:'Entry',x:['0','-1','-1']}],modes,
       operations:{primary:operation([0,1,0],0),alternate:operation([0,-1,0],1)}},
     target:{arm:['primary'],dispatch:['alternate'],delays:['3'],
       operations:{primary:['2'],alternate:['1']},reportRoutes:{cueEarly:[delays[0]],cueLate:[delays[1]],...(shape==='forced'?{cueTail:[delays[2]]}:{}),gate:['0'],done:['0']},
       alarmReport:null,orders:[['guard','fire','commit','deliver']],clock:'none'},
     specification:{deadline:'7',invariant:[{a:['-1','0','0'],b:String(-7*rate)}],
       goal:{modes:['Done'],predicates:[]}}}
 };
 const lower={format:PROGRAM,role:'provider',initial:0,rows:[
      {act:['wait'],on:{[JSON.stringify(['report','done',null])]:1}},{act:['finish'],on:{}}]};
 const source={format:SOURCE,native,lower,retained:[0,2],transient:[0],initial:['1']};

 // The two authors can supply these face formulas independently; neither
 // uses the full joint row, which is separately authored below for gating.
 const physical=face(source,'physical-successor',[
   {mode:'Entry',marginal:bits.map(b=>({at:'Signal'+b,p:'1/2'}))},
   ...bits.map(i=>({mode:'Signal'+i,marginal:bits.map(j=>({at:'Ready'+j,p:show(i===j?carry:sub(one,carry))}))}))]);
 const route=face(source,'queued-route',[
   {mode:'Entry',marginal:timingCells.map(b=>({at:[labels[b],delays[b]],
       p:show(shape==='forest'?(b===0?info:sub(one,info)):shape==='forced'?(b===2?q(1,2):q(1,4)):q(1,2))}))},
   ...bits.map(i=>({mode:'Signal'+i,marginal:[{at:['gate','0'],p:'1'}]}))]);
 const joint={format:QUANT,native,lower,retained:[0,2],transient:[0],
   chance:{initial:['1'],rows:[
      {mode:'Entry',atoms:idx.map(([b,d])=>({to:'Signal'+b,delivery:[labels[d],delays[d]],p:show(f([b,d]))}))},
      ...bits.map(i=>({mode:'Signal'+i,atoms:bits.map(j=>({to:'Ready'+j,delivery:['gate','0'],p:show(i===j?carry:sub(one,carry))}))}))
   ]}};
 return {source,views:{physical,route},joint};
};
const request=(b,floor)=>({invariant:[],modes:['Done'],predicates:[{a:['0',b?'1':'-1'],b:b?'1':'0'}],floor:show(floor)});
const aByCue=program=>Object.fromEntries(program.rows.flatMap(row=>Object.entries(row.on)).filter(([x])=>labels.includes(JSON.parse(x)[1]))
 .map(([x,i])=>[JSON.parse(x)[1],program.rows[i].act[0]]));
for(const [rate,offset,i,p] of [[2,0,q(2,5),q(4,5)],[3,1,q(3,7),q(7,8)],[5,2,q(1,3),q(3,4)]]){
 const a=family(rate,offset,'forest',i,p);
 const got=deriveOpenViewBoundary(a.source,a.views);
 assert.equal(got.status,'derived-open-view-boundary',JSON.stringify(got));
 const best=add(q(1,2),mul(i,sub(mul(q(2),p),one)));
 assert.equal(got.summary[0].authorized,3);
 const produced=[];
 for(const b of bits){
   const r=request(b,best),c=compileOpenViewClient(got.artifact,r);
   assert.equal(c.status,'quantitative-client-compiled',JSON.stringify(c));
   assert.equal(c.value,show(best));
   assert.deepEqual(new Set(Object.values(aByCue(c.artifact.program))),new Set(['cancel','wait']));
   const direct=compileStochasticRace(originalJob(a.joint,r));
   assert.equal(direct.status,'compiled-stochastic-timed',JSON.stringify(direct));
   assert.equal(direct.value,c.value);
   const passed=checkOpenViewAssembly(a.source,a.views,got.artifact,c.artifact,a.joint);
   assert.equal(passed.status,'checked-open-view-assembly',JSON.stringify(passed));
   assert.deepEqual(passed.native.program,c.artifact.program);
   const all=range(3).flatMap(k=>bits.map(j=>runStochasticRace(originalJob(a.joint,r),passed.native,{schedule:[k,j]})));
   assert(all.every(x=>x.status==='native-timed-completed'),JSON.stringify(all.filter(x=>x.status!=='native-timed-completed')));
   const total=xs=>show(sum(xs.map(x=>parse(x.probabilityOfPath))));
   assert.equal(total(all),'1');assert.equal(total(all.filter(x=>x.goal)),c.value);
   assert(all.some(x=>x.trace.some(e=>e.kind==='cancel'&&e.effect==='timer-removed')));
   assert(all.some(x=>x.trace.some(e=>e.kind==='fire')));
   produced.push(c.artifact);
 }
 assert.notDeepEqual(produced[0].program,produced[1].program);
 const run=runOpenViewAssembly(a.source,a.views,got.artifact,produced[0],a.joint,{schedule:[0,0]});
 assert.equal(run.status,'native-timed-completed',JSON.stringify(run));
 const reorder=cp(a.joint);reorder.chance.rows.reverse();reorder.chance.rows.forEach(r=>r.atoms.reverse());
 assert.equal(checkOpenViewAssembly(a.source,a.views,got.artifact,produced[0],reorder).status,'checked-open-view-assembly');
 const forged=cp(got.artifact);forged.evidence.rows[0].proof.mass[0]='1';
 assert.equal(runOpenViewAssembly(a.source,a.views,forged,produced[0],a.joint).status,'refused-before-dispatch');
 // Reassign one actual recipient. Static routing statistics describe the
 // same queue but are no longer scoped to this authorization or emitted image.
 const peer=cp(a.joint);peer.native.host.provider.reports.cueLate=peer.native.host.client.reports.cueLate;
 delete peer.native.host.client.reports.cueLate;
 peer.lower.rows[0].on[JSON.stringify(['report','cueLate',null])]=0;
 assert.equal(runOpenViewAssembly(a.source,a.views,got.artifact,produced[0],peer).status,'refused-before-dispatch');
 const moved=recheckQuantitativeOriginal(peer,produced[0]);
 assert.notEqual(moved.status,'native-timed-verified');
 const wrong=cp(a.joint);[wrong.chance.rows[0].atoms[0].p,wrong.chance.rows[0].atoms[2].p]=
   [wrong.chance.rows[0].atoms[2].p,wrong.chance.rows[0].atoms[0].p];
 assert.match(checkOpenViewAssembly(a.source,a.views,got.artifact,produced[0],wrong).reason,/joint rows/);

 // Same CHECKED conditional views and complete authorized support, two
 // distinct original positive joint laws. They induce different optimal
 // actual pre-commit choices; stale image misses at original native gate.
 const u=family(rate,offset,'cycle',p,p),v=family(rate,offset,'cycle',sub(one,p),p);
 assert.deepEqual(u.source,v.source);assert.deepEqual(u.views,v.views);
 const amb=deriveOpenViewBoundary(u.source,u.views);
 assert.equal(amb.status,'checked-ambiguous-open-views',JSON.stringify(amb));
 assert.equal(amb.mode,'Entry');assert.notDeepEqual(amb.first,amb.second);
 assert.equal(checkViewEvidence(u.source,u.views,amb.evidence).status,amb.status);
 assert.equal(compileOpenViewClient(amb.artifact,request(1,zero)).status,'open-view-derivation-unresolved');
 const w=add(mul(p,p),mul(sub(one,p),sub(one,p)));
 const r=request(1,w),x=compileStochasticRace(originalJob(u.joint,r)),y=compileStochasticRace(originalJob(v.joint,r));
 assert.equal(x.status,'compiled-stochastic-timed',JSON.stringify(x));
 assert.equal(y.status,'compiled-stochastic-timed',JSON.stringify(y));
 assert.equal(x.value,show(w));assert.equal(y.value,x.value);
 assert.notDeepEqual(aByCue(x.artifact.program),aByCue(y.artifact.program));
 const stale=recheckQuantitativeOriginal(v.joint,{request:r,program:x.artifact.program});
 assert.equal(stale.status,'native-timed-floor-missed',JSON.stringify(stale));
 assert.equal(stale.value,show(sub(one,w)));
 // A third authored original law with the SAME conditional marginals and
 // authority has no association; its best value is different as well.
 const independent=family(rate,offset,'cycle',q(1,2),p);
 assert.deepEqual(independent.views,u.views);
 const flat=compileStochasticRace(originalJob(independent.joint,r));
 assert.equal(flat.status,'floor-unattainable-in-exact-timed-profile');assert.equal(flat.best,'1/2');
 const missing=cp(a.views);missing.route.scope=u.views.route.scope;
 assert.equal(deriveOpenViewBoundary(a.source,missing).status,'open-view-derivation-unresolved');
 const invented=cp(a.views);invented.route.rows[0].marginal[0].at=['done','0'];
 assert.match(deriveOpenViewBoundary(a.source,invented).reason,/outside native incidence/);
 const reauthorized=cp(a.source);
 reauthorized.native.race.plant.modes.Entry.edges[1].dwell='1';
 const reseal={physical:face(reauthorized,'physical-successor',a.views.physical.rows),
   route:face(reauthorized,'queued-route',a.views.route.rows)};
 assert.match(deriveOpenViewBoundary(reauthorized,reseal).reason,/guard partition/);
 const impossible=cp(a.views);impossible.route.rows[0].marginal=[{at:['cueEarly','1/8'],p:'3/4'},{at:['cueLate','5/8'],p:'1/4'}];
 assert.equal(deriveOpenViewBoundary(a.source,impossible).status,'checked-incompatible-open-views');

 // Raw authorized incidence can have a cycle and nevertheless be
 // reconstructed exactly: matching marginals force its two edges to zero.
 const f=family(rate,offset,'forced',i,p),z=deriveOpenViewBoundary(f.source,f.views);
 assert.equal(z.status,'derived-open-view-boundary',JSON.stringify(z));
 assert.deepEqual(z.summary[0],{mode:'Entry',authorized:5,positive:3});
 assert.equal(z.artifact.evidence.rows[0].proof.zeroCuts.length,2);
 const c=compileOpenViewClient(z.artifact,request(1,p));
 assert.equal(c.value,show(p));assert.equal(c.status,'quantitative-client-compiled');
 assert.equal(checkOpenViewAssembly(f.source,f.views,z.artifact,c.artifact,f.joint).status,'checked-open-view-assembly');

 weights.push({rate,offset,exact:show(best),cycleValue:show(w),stale:stale.value,uncoupled:flat.best,distinctClients:2,
    scope:digest(got.artifact.joint.boundary).slice(0,12)});
}
console.log(JSON.stringify({status:'qualified-open-views-conformance-passed',structural,weights}));
