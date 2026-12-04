import assert from 'node:assert/strict';
import {add,sub,mul,rat,show,parse,zero} from '../interruptible-hybrid/source.mjs';
import {one,digest} from '../stochastic-interruptible-interaction/law.mjs';
import {compileStochasticRace,runStochasticRace} from '../stochastic-interruptible-interaction/synthesis.mjs';
import {synthesizeReferenceFactor,checkReferenceFactor,rebindProviderFactor,checkProviderRebind} from './factor.mjs';
import {CONTEXT,compileReboundClient,checkReboundAssembly,runReboundAssembly,recheckFixedUpper,directOriginalJob} from './synthesis.mjs';

const cp=structuredClone,bits=[0,1],Q=(n,d=1)=>rat(BigInt(n),BigInt(d)),s=(n,d=1)=>show(Q(n,d));
const z=['0','0','0','0'],vec=a=>a.map(String),OP=bits.map(b=>'prep'+b), U=bits.map(b=>'choose'+b);
const labels=['setup0','setup1','cue0','cue1','done'];
const mix=(idx,p)=>idx?p:sub(one,p);
function reset(updates){
 const rows=Array.from({length:4},(_,i)=>Array.from({length:4},(_,k)=>String(i===k?1:0))),bias=z.slice();
 for(const [n, [r,b]] of updates){rows[n]=vec(r);bias[n]=String(b);}
 return {rows,bias};
}
// Two independent authorship inputs: neither constructor consumes the
// other's quantitative or driver parameters. Crossed combinations still
// have to pass the original physically timed law.
function world(rate, hazard, p,flip=false){
 const mode=(rank,v,edges=[])=>({instantRank:rank,velocity:v,edges});
 const move=(to,report,{t=null,dwell='0',reset=null}={})=>({
     a:t===null?z:vec([1,0,0,0]),b:t??'0',dwell,to,report,reset});
 const action=(from,to,report,reset)=>({from,require:[],to,report,reset});
 const v=[show(rate),'0','0','0'], drift=[show(rate),show(hazard),'0','0'];
 const modes={
   ...Object.fromEntries(bits.map(b=>['Entry'+b,mode(4,v,[move('Prep'+b,'setup'+b,{t:show(rate)})])])),
   ...Object.fromEntries(bits.map(b=>['Prep'+b,mode(3,drift)])),
   Choice:mode(2,v,bits.flatMap(h=>bits.map(b=>move('Ready'+h,'cue'+b,{dwell:'1',reset:reset([[2,[[0,0,0,0],h]]])})))),
   ...Object.fromEntries(bits.map(b=>['Ready'+b,mode(1,v)])),
   Done:mode(0,z)
 };
 const ops=Object.fromEntries([...bits.map(b=>[OP[b],action(['Prep'+b],'Choice',null,reset([[1,[[0,0,0,0],0]]]))]),
   ...bits.map(b=>[U[b],action(['Ready0','Ready1'],'Done','done',reset([[3,[[0,0,b?-1:1,0],b]]]))])]);
 const plant={initial:bits.map(b=>({mode:'Entry'+b,x:vec([0,0,-1,-1])})),modes,operations:ops};
 const specification={deadline:'7',invariant:[{a:vec([0,-1,0,0]),b:'-3'}],goal:{modes:['Done'],predicates:[]}};
 const chance={initial:['1/2','1/2'],rows:[{mode:'Choice',atoms:bits.flatMap(h=>bits.map(b=>({
       to:'Ready'+h,delivery:['cue'+b,'0'],p:show(mul(Q(1,2),mix((h===b)!==flip,p)))
 })))}]};
 return {plant,specification,chance};
}
function backend(mode){
 const armed=mode==='timer', prep=OP.map(op=>armed?['arm',op,'1']:['dispatch',op]);
 return {
   race:{arm:armed?OP:[],dispatch:armed?U:[...OP,...U],delays:armed?['1']:[],
      operations:Object.fromEntries([...OP,...U].map(op=>[op,['1']])),
      reportRoutes:Object.fromEntries(labels.map(k=>[k,['0']])),alarmReport:null,orders:[['guard','fire','commit','deliver']],clock:'none'},
   addresses:Object.fromEntries([...OP,...U].map(op=>[op,(armed?'timer/':'direct/')+op])),
   host:{provider:{clock:armed?'exact':'none',start:[['wait']],
           reports:{setup0:prep,setup1:prep,done:[['finish']]}},
     client:{clock:'none',start:[['wait']],reports:{cue0:U.map(a=>['dispatch',a]),cue1:U.map(a=>['dispatch',a])}}},
   target:{actions:{idle:['wait'],'request-0':prep[0],'request-1':prep[1],settle:['finish']},
      observe:{setup0:'ready-0',setup1:'ready-1',done:'complete'}}
 };
}
function compose(w,d){
 const native={format:'timed-open-boundary/v1',race:{format:'interruptible-affine-race-v0',
   plant:w.plant,specification:w.specification,target:d.race},addresses:d.addresses,host:d.host};
 return {format:CONTEXT,native,target:d.target,chance:w.chance,retained:[1,3],transient:[1]};
}
const request=floor=>({invariant:[],modes:['Done'],predicates:[{a:['0','1'],b:'1'}],floor:show(floor)});
const all=xs=>show(xs.reduce((p,x)=>add(p,parse(x.probabilityOfPath)),zero));
const cases=[];
for(const [rate,p] of [[Q(1),Q(7,8)],[Q(3,2),Q(4,5)],[Q(2),Q(5,6)]]){
 const driver0=backend('direct'), driver1=backend('timer');
 const plant0=world(rate,Q(1),p),plant1=world(rate,Q(3,2),p,true);
 // Driver swaps leave literal authored physical operation laws in place;
 // plant swaps leave literal authored target and addresses intact.
 const base=compose(plant0,driver0),lower=synthesizeReferenceFactor(base.native,base.target);
 assert.equal(lower.status,'reference-factor-synthesized',JSON.stringify(lower));
 assert.equal(checkReferenceFactor(base.native,base.target,lower).status,'reference-factor-checked');
 const r=request(p),graph=lower.graph,identity=digest(graph), statistics=[];
 assert(new Set(graph.rows.map(x=>x.intent)).has('request-0'));
 assert(new Set(graph.rows.map(x=>x.intent)).has('request-1'));
 let firstUpper,firstBound;
 for(const [j,w] of [plant0,plant1].entries())for(const [k,d] of [driver0,driver1].entries()){
    const x=compose(w,d),a=rebindProviderFactor(graph,x.native,x.target);
    assert.equal(a.status,'provider-factor-rebound',JSON.stringify(a));
    const b=a.artifact,old=checkProviderRebind(graph,base.native,base.target,b);
    assert.equal(b.factor,identity);assert.equal(b.program.rows.length,graph.rows.length);
    for(const [i,row] of b.program.rows.entries()){
       assert.deepEqual(row.act,x.target.actions[graph.rows[i].intent]); // no local lower search
       for(const [k,j] of Object.entries(row.on))assert.equal(j,graph.rows[i].on[x.target.observe[JSON.parse(k)[1]]]);
    }
    if(j||k)assert.equal(old.status,'retained-factor-evidence-rejected');
    if(k)assert.notDeepEqual(b.program,lower.reference.program);
    const fresh=synthesizeReferenceFactor(x.native,x.target);
    assert.equal(fresh.status,'reference-factor-synthesized',JSON.stringify(fresh));
    const c=compileReboundClient(graph,x,b,r);
    assert.equal(c.status,'rebound-client-compiled',JSON.stringify(c));
    assert.equal(c.checked.causal,'native-causal-graph-realized');
    assert.equal(c.checked.provider.provider,'checked-native-universal-provider');
    assert.equal(c.checked.quantitative.value,show(p));
    const cmp=compileStochasticRace(directOriginalJob(x,b,r));
    assert.equal(cmp.status,'compiled-stochastic-timed',JSON.stringify(cmp));
    assert.equal(cmp.value,c.checked.quantitative.value);
    const original=checkReboundAssembly(graph,x,b,c.artifact);
    assert.equal(original.status,'checked-rebound-assembly');assert.deepEqual(original.native.artifact.program,c.artifact.client.program);
    const concrete=bits.flatMap(i=>[0,1,2,3].map(t=>runStochasticRace(directOriginalJob(x,b,r),original.native.artifact,{schedule:[i,t]})));
    assert(concrete.every(t=>t.status==='native-timed-completed'),JSON.stringify(concrete.filter(t=>t.status!=='native-timed-completed')));
    assert.equal(all(concrete),'1');assert.equal(all(concrete.filter(t=>t.goal)),show(p));
    for(const t of concrete){
      const m=t.trace.find(e=>e.kind==='commit'&&/\/prep[01]$/.test(e.address));
      assert(m);assert.equal(m.at,k?'3':'2');
      assert.equal(t.trace.some(e=>e.kind==='fire'&&e.timerOwner==='provider'),Boolean(k));
    }
    assert.equal(runReboundAssembly(graph,x,b,c.artifact,{schedule:[0,0]}).status,'native-timed-completed');
    if(!j&&!k){firstUpper=c.artifact.client;firstBound=b;}
    else{
      const stale=recheckFixedUpper(x,b,firstUpper);
      assert.equal(stale.status,j?'native-timed-floor-missed':'native-timed-verified',JSON.stringify(stale));
      assert.equal(stale.value,show(j?sub(one,p):p));
    }
    statistics.push({plant:j,driver:k,value:show(p),factor:identity.slice(0,12)});
 }

 // Support proof does not read chance at all: a chance-only change can
 // keep the same already checked lower receipt but not its upper floor.
 const chanceOnly=compose({...plant0,chance:plant1.chance},driver0);
 assert.equal(checkProviderRebind(graph,chanceOnly.native,chanceOnly.target,firstBound).status,'checked-provider-rebind');
 assert.equal(recheckFixedUpper(chanceOnly,firstBound,firstUpper).status,'native-timed-floor-missed');
 assert.equal(compileReboundClient(graph,chanceOnly,firstBound,r).status,'rebound-client-compiled');

 // Neither locally acceptable variant implies their crossed combination.
 // The original continuous hold, before any new proof export, refutes it.
 const strong=world(rate,Q(7,4),p,true), justPlant=compose(strong,driver0), crossed=compose(strong,driver1);
 assert.equal(rebindProviderFactor(graph,justPlant.native,justPlant.target).status,'provider-factor-rebound');
 const bad=rebindProviderFactor(graph,crossed.native,crossed.target);
 assert.equal(bad.status,'retained-factor-provider-refuted',JSON.stringify(bad));
 assert.match(bad.reason,/continuous invariant/);
 const missing=cp(base.target);delete missing.observe.setup0;
 assert.equal(rebindProviderFactor(graph,base.native,missing).status,'retained-factor-causal-gap');
 const drop=cp(base.native);drop.host.provider.reports.setup0=[base.target.actions['request-1']];
 const missingGrant=rebindProviderFactor(graph,drop,base.target);
 assert.equal(missingGrant.status,'retained-factor-causal-gap',JSON.stringify(missingGrant));
 assert.match(missingGrant.reason,/native grant/);
 const swap=cp(base.target);[swap.observe.setup0,swap.observe.setup1]=[swap.observe.setup1,swap.observe.setup0];
 assert.equal(rebindProviderFactor(graph,base.native,swap).status,'retained-factor-provider-refuted');
 const forged=cp(firstBound);forged.program.rows.find(r=>r.act[1]==='prep0').act=['dispatch','prep1'];
 assert.equal(checkProviderRebind(graph,base.native,base.target,forged).status,'retained-factor-evidence-rejected');
 cases.push({rate:show(rate),statistics,staleValue:show(sub(one,p)),crossed:bad.reason});
}
console.log(JSON.stringify({status:'rebindable-controller-factors-conformance-passed',cases}));
