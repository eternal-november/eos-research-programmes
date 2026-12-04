import assert from 'node:assert/strict';
import {rat,parse,show,add,sub,zero} from '../interruptible-hybrid/source.mjs';
import {PROGRAM,one,digest} from '../stochastic-interruptible-interaction/law.mjs';
import {compileStochasticRace,certifyStochasticRace,runStochasticRace} from '../stochastic-interruptible-interaction/synthesis.mjs';
import {SOURCE,deriveQuantitativeBoundary,checkQuantitativeBoundary,originalJob} from './boundary.mjs';
import {compileQuantitativeClient,checkQuantitativeAssembly,recheckQuantitativeOriginal,runQuantitativeAssembly} from './client.mjs';
const BITS=[0,1],cp=structuredClone;
const key=l=>JSON.stringify(['report',l,null]);
const names=(n,k)=>[n,String(k)].join('');
const z4=()=>Array(4).fill('0');
const vec=a=>a.map(String);
function reset(updates){
 const rows=Array.from({length:4},(_,i)=>Array.from({length:4},(_,k)=>String(i===k?1:0))),bias=z4();
 for(const [j,[row,b]] of updates){rows[j]=vec(row);bias[j]=String(b);}
 return {rows,bias};
}
const set=(j,k)=>reset([[j,[[0,0,0,0],k]]]);
const end=(flip)=>reset([[2,[[0,flip?-1:1,0,0],flip?1:0]],[3,[[0,0,0,1],-1]]]);
const edge=(i,sgn,b,dwell,to,report=null,reset=null)=>({a:z4().map((v,k)=>i===k?String(sgn):v),
 b:String(b),dwell,to,reset,report});
function family(n,rate,p){
 const deadline=show(rat(BigInt(11*n+1),2n));
 const mode=(instantRank,edges=[])=>({instantRank,velocity:vec([rate,0,0,0]),edges});
 const modeNames=(q)=>BITS.map(k=>names(q,k));
 const pick=(f,delay,to,rep)=>[
   edge(f,-1,0,delay,names(to,0),rep?.(0)??null),
   edge(f,1,1,delay,names(to,1),rep?.(1)??null)
 ];
 const hold=(dwell,to,report=null)=>edge(-1,0,0,dwell,to,report);
 const all={Settling:mode(6,[edge(3,-1,0,'0','Done','finish'),edge(3,1,1,'0','Reveal')]),
   Reveal:mode(5,pick(2,'1/4','Observed',i=>names('quality',i))),
   Done:mode(0)};
 for(const k of BITS){
   all[names('First',k)]=mode(2);
   all[names('Ready',k)]=mode(2);
   all[names('Observed',k)]=mode(4,pick(1,'1/4','Carry',()=> 'again'));
   // The latent value is not reset at the call boundary. The next hidden
   // transition is conditioned on it after one unit of real elapsed time.
   all[names('Carry',k)]=mode(3,BITS.map(j=>edge(-1,0,0,'1',names('Signal',j),'window',set(1,j))));
   all[names('Signal',k)]=mode(2,[hold('3',names('Ready',k),'access')]);
 }
 const receiver={from:[...modeNames('First'),...modeNames('Ready')],require:[],to:'Settling'};
 const race={format:'interruptible-affine-race-v0',
   plant:{initial:BITS.map(i=>({mode:names('First',i),x:vec([0,i,-1,n])})),modes:all,
      operations:{primary:{...receiver,reset:end(false),report:null},alternate:{...receiver,reset:end(true),report:null}}},
   target:{arm:['primary'],dispatch:['alternate'],delays:['3'],operations:{primary:['2'],alternate:['1']},
      reportRoutes:{quality0:['0'],quality1:['0'],again:['0'],window:['0'],access:['0'],finish:['0']},
      alarmReport:null,orders:[['guard','fire','commit','deliver']],clock:'none'},
   specification:{deadline,invariant:[{a:vec([-1,0,0,0]),b:show(rat(BigInt(-rate*(11*n+1)),2n))}],
      goal:{modes:['Done'],predicates:[{a:['0','0','0','-1'],b:'0'},{a:['0','0','0','1'],b:'0'}]}}};
 const native={format:'timed-open-boundary/v1',race,addresses:{primary:'shared/primary',alternate:'shared/alternate'},
   host:{provider:{clock:'none',start:[['arm','primary','3']],reports:{again:[['arm','primary','3']],finish:[['finish']]}},
      client:{clock:'none',start:[['wait']],reports:{quality0:[['wait']],quality1:[['wait']],
        window:[['wait'],['cancel']],access:[['wait'],['dispatch','alternate']]}}}};
 const lower={format:PROGRAM,role:'provider',initial:0,rows:[
   {act:['arm','primary','3'],on:{[key('again')]:0,[key('finish')]:1}},{act:['finish'],on:{}}
 ]};
 const chance={initial:['1/2','1/2'],rows:BITS.map(k=>({mode:names('Carry',k),atoms:BITS.map(j=>({
    to:names('Signal',j),delivery:['window','0'],p:show(j===k?p:sub(one,p))
 }))}))};
 return {format:SOURCE,native,lower,chance,retained:[2,0,3],transient:[0,3],
   modeMap:Object.fromEntries(Object.keys(all).map(q=>[q,q.replace(/[01]$/,'')]))};
}
const request=(bit,floor)=>({invariant:[{a:['0','1'],b:'0'}],modes:['Done'],
   predicates:[{a:[bit?'1':'-1','0','0'],b:bit?'1':'0'}],floor:show(floor)});
const schedules=n=>Array.from({length:2**n},(_,x)=>Array.from({length:n},(_,k)=>(x>>k)&1));
function staticClient(flip){
 const on={...Object.fromEntries(['quality0','quality1','access'].map(l=>[key(l),0])),[key('window')]:flip?1:0};
 return {format:PROGRAM,role:'client',initial:0,rows:[
  {act:['wait'],on},{act:['cancel'],on:{[key('access')]:2}},
  {act:['dispatch','alternate'],on:{[key('quality0')]:0,[key('quality1')]:0}}
 ]};
}
function fixedMarginals(s,flip,n){
 const j=originalJob(s,request(1,zero)),p=certifyStochasticRace(j,staticClient(flip));
 assert.equal(p.status,'native-timed-verified',JSON.stringify(p));
 const margins=Array.from({length:n},()=>new Map());
 const join=(m,ks,w)=>m.set(ks,add(m.get(ks)??zero,w));
 for(const schedule of schedules(n)){
   const r=runStochasticRace(j,p.artifact,{schedule});
   assert.equal(r.status,'native-timed-completed',JSON.stringify(r));
   const weight=parse(r.probabilityOfPath);
   let call=0,span=[];
   for(const t of r.trace){
      span.push(t);
      if(t.kind==='deliver'&&t.label==='again'){
         join(margins[call++],JSON.stringify(span),weight);span=[];
      }
   }
   join(margins[call],JSON.stringify([span,r.goal]),weight);
 }
 return margins.map(m=>[...m.entries()].map(([k,p])=>[k,show(p)]).sort((a,b)=>a[0].localeCompare(b[0])));
}
const table=[];
for(const [n,rate,p] of [[2,2,rat(7n,8n)],[2,3,rat(4n,5n)],[3,2,rat(3n,4n)]]){
 const s=family(n,rate,p),a=deriveQuantitativeBoundary(s);
 assert.equal(a.status,'derived-quantitative-boundary',JSON.stringify(a));
 const {artifact}=a,G=artifact.boundary;
 assert.equal(checkQuantitativeBoundary(s,artifact).status,'checked-quantitative-boundary');
 const neutral=family(n,rate,rat(1n,2n));assert.deepEqual(neutral.native,s.native);
 for(const flip of [false,true])assert.deepEqual(fixedMarginals(s,flip,n),fixedMarginals(neutral,flip,n));
 const weak=deriveQuantitativeBoundary(neutral);
 assert.equal(weak.status,'derived-quantitative-boundary',JSON.stringify(weak));
 assert(a.checked.boundaryStates>a.checked.equallyLabelledSupportStates,JSON.stringify(a.checked));
 assert.equal(a.checked.equallyLabelledSupportStates,weak.checked.equallyLabelledSupportStates);
 assert.equal(weak.checked.boundaryStates,weak.checked.equallyLabelledSupportStates);

 const produced=[];
 for(const bit of BITS){
   const r=request(bit,p),c=compileQuantitativeClient(G,r);
   assert.equal(c.status,'quantitative-client-compiled',JSON.stringify(c));assert.equal(c.value,show(p));
   assert.equal(c.artifact.boundary,digest(G));
   const direct=compileStochasticRace(originalJob(s,r));
   assert.equal(direct.status,'compiled-stochastic-timed',JSON.stringify(direct));assert.equal(direct.value,c.value);
   const checked=checkQuantitativeAssembly(s,artifact,c.artifact);
   assert.equal(checked.status,'checked-quantitative-assembly',JSON.stringify(checked));
   assert.deepEqual(checked.native.artifact.program,c.artifact.program);
   let hit=zero,mass=zero,cancelled=0;
   for(const schedule of schedules(n)){
     const run=runStochasticRace(originalJob(s,r),checked.native.artifact,{schedule});
     assert.equal(run.status,'native-timed-completed',JSON.stringify(run));
     assert.equal(run.trace.filter(t=>t.kind==='commit').length,n);
     assert.equal(run.trace.filter(t=>t.kind==='deliver'&&t.label==='window').length,n-1);
     for(const event of run.trace.filter(t=>t.kind==='cancel')){assert.equal(event.effect,'timer-removed');cancelled++;}
     const w=parse(run.probabilityOfPath);mass=add(mass,w);if(run.goal)hit=add(hit,w);
   }
   assert(cancelled>0);assert.equal(show(mass),'1');assert.equal(show(hit),c.value);
   assert.equal(checkQuantitativeAssembly(neutral,artifact,c.artifact).status,'quantitative-boundary-evidence-rejected');
   const rebound=recheckQuantitativeOriginal(neutral,c.artifact);
   assert.equal(rebound.status,'native-timed-floor-missed',JSON.stringify(rebound));
   assert.equal(rebound.value,'1/2');
   const replacement=compileQuantitativeClient(weak.artifact.boundary,r);
   assert.equal(replacement.status,'client-floor-unattainable-in-quantitative-boundary');assert.equal(replacement.best,'1/2');
   produced.push(c.artifact);
 }
 assert.notDeepEqual(produced[0].program,produced[1].program);
 // An independently authored transient invariant constrains the
 // original continuous prefix, not merely the retained terminal score.
 const stricter={...request(1,zero),invariant:[{a:['-1','0'],b:'0'}]};
 assert.equal(compileQuantitativeClient(G,stricter).status,'no-safe-client-in-quantitative-boundary');
 const unsafe=recheckQuantitativeOriginal(s,{...produced[1],request:stricter});
 assert.equal(unsafe.status,'native-timed-safety-rejected');assert.match(unsafe.reason,/continuous prefix/);
 if(n===2&&rate===2){
   const exactCopy=family(n,rate,one),d=deriveQuantitativeBoundary(exactCopy);
   assert.equal(d.status,'derived-quantitative-boundary',JSON.stringify(d));
   const sure=compileQuantitativeClient(d.artifact.boundary,request(1,one));
   assert.equal(sure.status,'quantitative-client-compiled');
   assert.equal(checkQuantitativeAssembly(exactCopy,d.artifact,sure.artifact).value,'1');
 }
 const run=runQuantitativeAssembly(s,artifact,produced[0],{schedule:schedules(n)[0]});
 assert.equal(run.status,'native-timed-completed');
 const broken=cp(artifact),f=broken.boundary.nodes.find(x=>x.arcs.length>=2&&x.arcs.every(a=>a.input===null));
 assert(f);[f.arcs[0].p,f.arcs[1].p]=[f.arcs[1].p,f.arcs[0].p];
 assert.equal(checkQuantitativeBoundary(s,broken).status,'quantitative-boundary-evidence-rejected');
 const support=cp(artifact);support.support.flowEvidence[0].proof.groups.pop();
 assert.equal(checkQuantitativeBoundary(s,support).status,'quantitative-boundary-evidence-rejected');
 const unweighted=cp(artifact);const x=unweighted.boundary.nodes.find(x=>x.color.observation==='start');
 x.color.observation='privileged-clock';assert.equal(checkQuantitativeBoundary(s,unweighted).status,'quantitative-boundary-evidence-rejected');
 table.push({calls:n,rate,verified:show(p),lostDependence:'1/2',native:a.checked.nativeStates,
   summary:a.checked.boundaryStates,support:a.checked.equallyLabelledSupportStates,replays:2*2**n,clients:produced.map(c=>c.program.rows.length)});
}
console.log(JSON.stringify({status:'quantitative-timed-interface-conformance-passed',families:table}));
