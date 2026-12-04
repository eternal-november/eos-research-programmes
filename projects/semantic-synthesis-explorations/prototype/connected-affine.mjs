import {add,sub,mul,div,neg,zero,one,rational,show,parseRat} from './rational.mjs';
import {synthesizeEpistemicOpenAssembly} from './epistemic-open-synthesis.mjs';
import {synthesizeOpenAssembly} from './open-assembly-synthesis.mjs';
import {checkOpenAssembly,installOpenAssembly} from './open-assembly.mjs';
import {qualifyRetainedBindings} from './retained-binding-witness.mjs';

const kind='connected-affine-open-assembly',mode='exact-rational-boundary/v1';
const rec=x=>x!==null&&typeof x==='object'&&!Array.isArray(x);
const exact=(x,ks)=>rec(x)&&Object.keys(x).length===ks.length&&ks.every(k=>Object.hasOwn(x,k));
const validName=x=>typeof x==='string'&&x.length>0&&x.length<=256;
const int=x=>Number.isSafeInteger(x)&&!Object.is(x,-0);
const J=JSON.stringify, clone=structuredClone;
function fail(status,reason,detail){throw Object.assign(Error(reason),{status,detail});}
const expect=(ok,reason)=>{if(!ok)fail('invalid-affine-source',reason);};
const unresolved=(reason,detail)=>({status:'connected-affine-unresolved',reason,...(detail?{detail}:{})});
function parse(x){
 expect(typeof x==='string'&&x.length<=128,'expected bounded exact rational literal');
 const r=parseRat(x);expect(r!==null,'invalid exact rational literal');return r;
}
const key=(inst,v)=>J([inst,v]);
const Q=x=>rational(BigInt(x),1n);
function bounded(q){
 if(q.n.toString(2).length>65536||q.d.toString(2).length>65536)
   fail('connected-affine-unresolved','exact rational analysis bit budget exhausted');
 return q;
}
function plus(row,i,q){
 const v=bounded(add(row.get(i)??zero,q));if(v.n===0n)row.delete(i);else row.set(i,v);
}
const row=(terms,d=zero)=>{
 const a=new Map();for(const [i,q] of terms)plus(a,i,q);return {a,d};
};
function getScope(job){
 expect(exact(job,['kind','world','initial','target','specification'])&&job.kind===kind,'expected a connected exact affine open assembly source');
 const w=job.world;
 expect(exact(w,['profile','quantities','sorts','cells','components','operations'])&&w.profile===mode&&
   Array.isArray(w.quantities)&&w.quantities.length>0&&w.quantities.every(validName)&&
   new Set(w.quantities).size===w.quantities.length&&[w.sorts,w.cells,w.components,w.operations].every(rec),
   'declared scalar quantity systems, finite registers and affine components required');
 const qty=new Set(w.quantities),sorts=new Map(Object.entries(w.sorts));
 for(const [s,t] of sorts)expect(validName(s)&&exact(t,['quantity','values'])&&qty.has(t.quantity)&&
   Array.isArray(t.values)&&t.values.length>0&&t.values.length<=4096&&t.values.every(int)&&
   new Set(t.values).size===t.values.length,'invalid finite external sort '+s);
 const cells=new Map(Object.entries(w.cells));
 for(const [c,s] of cells)expect(validName(c)&&sorts.has(s),'undeclared finite register sort');
 const comps=new Map();
 for(const [name,c] of Object.entries(w.components)){
   expect(validName(name)&&exact(c,['ports','latent','laws'])&&rec(c.ports)&&rec(c.latent)&&Array.isArray(c.laws),
     'component requires named ports, freshly scoped latent variables and equations');
   const vs=new Map([...Object.entries(c.ports),...Object.entries(c.latent)]);
   expect(vs.size===Object.keys(c.ports).length+Object.keys(c.latent).length&&
     [...vs].every(([n,u])=>validName(n)&&qty.has(u)),'ambiguous component variable or unknown quantity');
   const laws=c.laws.map(e=>{
     expect(exact(e,['quantity','terms','equals'])&&qty.has(e.quantity)&&rec(e.terms),'invalid typed equation');
     return {terms:Object.entries(e.terms).map(([n,q])=>{
       expect(vs.has(n),'undeclared equation variable');
       if(typeof q==='string'){expect(vs.get(n)===e.quantity,'different quantity needs explicit linear coefficient type');return [n,parse(q)];}
       expect(exact(q,['from','to','scalar'])&&q.from===vs.get(n)&&q.to===e.quantity,
         'coefficient quantity signature disagrees with equation');
       return [n,parse(q.scalar)];
     }),d:parse(e.equals)};
   });
   comps.set(name,{ports:new Map(Object.entries(c.ports)),vars:vs,laws});
 }
 return {w,qty,sorts,cells,comps};
}
function network(name,op,model,charge,drawBindings=new Map()){
 const {comps,cells,sorts}=model;
 expect(validName(name)&&exact(op,['instances','connect','read','write','report','disabled','behavior'])&&
   rec(op.instances)&&Object.keys(op.instances).length>0&&Array.isArray(op.connect)&&
   rec(op.read)&&rec(op.write)&&Array.isArray(op.disabled)&&['functional','demonic-support'].includes(op.behavior),
   'operation requires declared affine instances, connections and explicit boundary interpretation');
 const ids=new Map(),inst=new Map(),eq=[];
 for(const [id,c] of Object.entries(op.instances)){
   expect(validName(id)&&comps.has(c),'unknown affine component instance');
   const m=comps.get(c);inst.set(id,m);
   for(const v of m.vars.keys()){charge();ids.set(key(id,v),ids.size);}
   for(const e of m.laws){charge(1+e.terms.length);eq.push(row(e.terms.map(([v,q])=>[ids.get(key(id,v)),q]),e.d));}
 }
 const privateVars=ids.size;
 const at=ref=>{
   expect(Array.isArray(ref)&&ref.length===2&&inst.get(ref[0])?.ports.has(ref[1]),
     'connection must name an existing instance port, never its latent variable');
   return {i:ids.get(key(...ref)),qty:inst.get(ref[0]).ports.get(ref[1])};
 };
 for(const c of op.connect){
   if(exact(c,['identify'])&&Array.isArray(c.identify)&&c.identify.length>=2){
     const es=c.identify.map(at);expect(new Set(es.map(x=>x.i)).size===es.length&&es.every(x=>x.qty===es[0].qty),
       'identification needs distinct ports of the same quantity');
     for(const e of es.slice(1)){charge(2);eq.push(row([[es[0].i,one],[e.i,neg(one)]]));}
   }else{
     expect(exact(c,['balance'])&&Array.isArray(c.balance)&&c.balance.length>=2&&
       c.balance.every(e=>exact(e,['at','sign'])&&[1,-1].includes(e.sign)),'invalid oriented balance');
     const es=c.balance.map(e=>({...at(e.at),sign:e.sign}));expect(new Set(es.map(x=>x.i)).size===es.length&&
       es.every(x=>x.qty===es[0].qty),'balance needs distinct ports of the same quantity');
     charge(es.length);eq.push(row(es.map(e=>[e.i,Q(e.sign)])));
   }
 }
 let width=privateVars;
 function fields(bindings){
   return [...bindings].sort(([a],[b])=>a<b?-1:a>b?1:0).map(([n,{sort,port}])=>{
     const d=sorts.get(sort),b=at(port);
     expect(d&&b.qty===d.quantity,'register boundary quantity does not match bound port');
     const i=width++;charge(2);eq.push(row([[b.i,one],[i,neg(one)]]));
     return {n,i,sort,values:d.values};
   });
 }
 const stateBindings=fs=>Object.entries(fs).map(([n,port])=>[n,{sort:cells.get(n),port}]);
 const reads=fields(stateBindings(op.read)),writes=fields(stateBindings(op.write)),draws=fields(drawBindings);
 expect(exact(op.report,['at','codes'])&&rec(op.report.codes)&&Object.keys(op.report.codes).length>0,
   'missing explicit finite raw report codec');
 const b=at(op.report.at),i=width++,seen=new Set(),codes=Object.entries(op.report.codes).map(([x,label])=>{
   const z=parse(x),k=show(z);expect(!seen.has(k)&&validName(label),'ambiguous or invalid raw report code');
   seen.add(k);return {z,label};
 });
 charge(2);eq.push(row([[b.i,one],[i,neg(one)]]));
 const pre=new Map(reads.map(d=>[d.n,d.values]));
 for(const d of op.disabled)expect(rec(d)&&Object.keys(d).every(k=>pre.get(k)?.includes(d[k])),
   'explicit disable guard must name only typed pre-state coordinates');
 return {name,op,privateVars,width,eq,reads,writes,draws,report:{i,codes}};
}

// Projection by exact rational row operations. Eliminate precisely the
// private variables; the surviving equations are all and only the
// compatibility conditions on the retained tuple.
function eliminate(eq,first,last,charge){
 const work=eq.map(r=>({a:new Map(r.a),d:r.d}));let pivot=0;
 for(let k=first;k<last;k++){
   let j=pivot;
   while(j<work.length){charge();if(work[j].a.has(k))break;j++;}
   if(j===work.length)continue;
   [work[j],work[pivot]]=[work[pivot],work[j]];
   const p=work[pivot++];
   for(j=pivot;j<work.length;j++){
     charge();
     const r=work[j],a=r.a.get(k);
     if(a===undefined)continue;
     const t=bounded(div(a,p.a.get(k)));charge(p.a.size);
     for(const [i,v] of p.a)plus(r.a,i,neg(mul(t,v)));
     r.d=bounded(sub(r.d,mul(t,p.d)));
   }
 }
 return {rank:pivot,rest:work.slice(pivot)};
}
const rowOK=r=>r.a.size>0||r.d.n===0n;
function specialize(eq,values,charge){
 return eq.map(r=>{
   let d=r.d;const a=new Map();
   for(const [i,v] of r.a){
     charge();if(values.has(i))d=bounded(sub(d,mul(v,values.get(i))));
     else a.set(i,v);
   }
   return {a,d};
 });
}
// Independent direct feasibility check, on the unprojected authored
// equations after fixing a complete boundary tuple. Use integer
// cross-multiplication, not the compiler's rational pivot routine.
function directConsistent(eq,values,charge){
 const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b){charge();[a,b]=[b,a%b];}return a;};
 const abs=a=>a<0n?-a:a;
 const size=x=>{if(abs(x).toString(2).length>65536)fail('connected-affine-unresolved','exact integer analysis bit budget exhausted');};
 const reduce=(a,d)=>{
   let g=abs(d);for(const v of a.values())g=gcd(g,v);
   if(g>1n){for(const [k,v] of a)a.set(k,v/g);d/=g;}
   return {a,d};
 };
 const basis=new Map();
 for(const e of specialize(eq,values,charge)){
   let h=e.d.d;
   for(const q of e.a.values()){charge();h=h/gcd(h,q.d)*q.d;size(h);}
   let a=new Map([...e.a].map(([k,q])=>[k,q.n*(h/q.d)])),d=e.d.n*(h/e.d.d);
   ({a,d}=reduce(a,d));
   while(a.size){
     charge(a.size);let k=0;for(const i of a.keys())if(i>k)k=i;
     const prior=basis.get(k);
     if(!prior){basis.set(k,{a,d});break;}
     const u=prior.a.get(k),v=a.get(k);
     for(const i of new Set([...a.keys(),...prior.a.keys()])){
       charge();const z=(a.get(i)??0n)*u-(prior.a.get(i)??0n)*v;size(z);
       if(z===0n)a.delete(i);else a.set(i,z);
     }
     d=d*u-prior.d*v;size(d);({a,d}=reduce(a,d));
   }
   if(!a.size&&d!==0n)return false;
 }
 return true;
}
function product(domains,step,charge){
 const n=domains.length,a=Array(n).fill(0);
 do{
   charge(1+n);
   step(a.map((i,j)=>domains[j][i]));
   let k=n-1;
   while(k>=0&&++a[k]===domains[k].length)a[k--]=0;
   if(k<0)break;
 }while(true);
}
function connectionAnalysis(world,{method='project',maxAlgebra=1500000,maxBoundary=120000,bindingWitness}={}){
 expect(['project','direct'].includes(method)&&[maxAlgebra,maxBoundary].every(x=>int(x)&&x>0),
   'explicit positive analysis budgets required');
 // The interpretation consumes a world declaration, independently of
 // the operational scheduler, authored objective and choice modality.
 const binding=qualifyRetainedBindings(world,bindingWitness);
 if(binding.status!=='checked-retained-bindings')
   fail(binding.status,binding.reason??'unresolved named retained bindings',binding);
 const m=getScope({kind,world:binding.world,initial:null,target:null,specification:null});
 const metrics={operations:0,probes:0,algebra:0,residualRows:0,latentFree:Object.create(null)};
 const charge=(n=1)=>{
   metrics.algebra+=n;if(metrics.algebra>maxAlgebra)
     fail('connected-affine-unresolved','exact affine analysis budget exhausted',{...metrics});
 };
 const tick=(n)=>{
   charge(n);if(++metrics.probes>maxBoundary)
     fail('connected-affine-unresolved','finite boundary enumeration budget exhausted',{...metrics});
 };
 function prepare(name,drawBindings){
   const op=m.w.operations[name],s=network(name,op,m,charge,drawBindings);metrics.operations++;
   const {eq,reads,writes,draws,report,width,privateVars}=s;
   const projection=method==='project'?eliminate(eq,0,privateVars,charge):null;
   const residual=projection?.rest??null;
   if(projection){
     metrics.residualRows+=residual.length;
     metrics.latentFree[name]=privateVars-projection.rank;
   }
   const disabled=when=>op.disabled.some(g=>Object.entries(g).every(([k,v])=>when[k]===v));
   function outcomes(when,draw={}){
     const entry=new Map([...reads.map(t=>[t.i,Q(when[t.n])]),...draws.map(t=>[t.i,Q(draw[t.n])])]);
     const out=new Map(),detail={operation:name,when,...(draws.length?{draw}:{})};
     product([...writes.map(t=>t.values),report.codes],tuple=>{
       const v=tuple.at(-1),writesValues=new Map(writes.map((t,j)=>[t.i,Q(tuple[j])]));
       const b=new Map([...entry,...writesValues,[report.i,v.z]]);
       // Projected and direct membership act on the whole boundary.
       const admits=residual?specialize(residual,b,charge).every(r=>r.a.size===0&&rowOK(r)):
         directConsistent(eq,b,charge);
       if(admits){
         const z={label:v.label,patch:Object.fromEntries(writes.map((t,j)=>[t.n,tuple[j]]))};out.set(J(z),z);
       }
     },tick);
     if(!out.size){
       const equationsAdmit=residual?
         eliminate(specialize(residual,entry,charge),privateVars,width,charge).rest.every(rowOK):
         directConsistent(eq,entry,charge);
       fail(equationsAdmit?'no-typed-affine-boundary':'inconsistent-affine-connection',
        equationsAdmit?'equations admit a rational solution but no declared finite output/report tuple':
          'an admitted entry has no joint equation solution',detail);
     }
     if(op.behavior==='functional'&&out.size!==1)
       fail('underdetermined-affine-boundary','more than one exposed continuation at a functional boundary',
         {...detail,alternatives:[...out.values()].slice(0,2)});
     return [...out.values()];
   }
   return {reads,writes,disabled,outcomes};
 }
 return {m,prepare,metrics,bindingWitness:binding.witness,product:(domains,step)=>product(domains,step,tick),charge};
}
function elaborateConnectedAffine(job,{method='project',...options}={}){
 try{
   const src=clone(job);
   expect(exact(src,['kind','world','initial','target','specification'])&&src.kind===kind,
     'expected a connected exact affine open assembly source');
   const a=connectionAnalysis(src.world,{...options,method}),{m,metrics}=a;
   const ops=Object.keys(m.w.operations).map(name=>{
     const {reads,writes,disabled,outcomes}=a.prepare(name),cases=[];
     a.product(reads.map(t=>t.values),pre=>{
       const when=Object.fromEntries(reads.map((t,j)=>[t.n,pre[j]]));
       cases.push(disabled(when)?{when,disabled:true}:{when,outcomes:outcomes(when)});
     });
     return [name,{read:Object.fromEntries(reads.map(t=>[t.n,t.sort])),
       write:Object.fromEntries(writes.map(t=>[t.n,t.sort])),cases}];
   });
   const lowered={kind:'open-controller-assembly',worldDescription:{
     semantics:'support',sorts:Object.fromEntries([...m.sorts].map(([k,t])=>[k,t.values])),
     cells:Object.fromEntries(m.cells),modules:{Connected:Object.fromEntries(ops)},
     bind:{Connected:Object.fromEntries([...m.cells].map(([c])=>[c,c]))},
     sync:Object.fromEntries(ops.map(([name])=>[name,{with:[['Connected',name]],report:'Connected'}]))},
     initial:src.initial,target:src.target,specification:src.specification};
   return {status:'connected-affine-elaborated',job:lowered,bindingWitness:a.bindingWitness,summary:{method,...metrics}};
 }catch(e){return {status:e.status??'connected-affine-unresolved',reason:e.message,...(e.detail?{detail:e.detail}:{})};}
}
function checkedLaws(source,options){
 const project=elaborateConnectedAffine(source,{...options,method:'project'});
 const direct=elaborateConnectedAffine(source,{...options,method:'direct',bindingWitness:options.bindingWitness??project.bindingWitness});
 if(project.status!==direct.status)return unresolved('projection and direct source replay differ or analysis is incomplete',
   {project:project.status,direct:direct.status,projectionReason:project.reason,directReason:direct.reason});
 if(project.status!=='connected-affine-elaborated'){
   return J(project)===J(direct)?project:unresolved('source diagnostic not reproduced by direct replay',{project,direct});
 }
 if(J(project.job)!==J(direct.job))
   return unresolved('derived full joint boundary law disagrees with direct authored equations');
 return {status:'matched',project,direct};
}
function synthesizeConnectedAffine(job,sketch,options={}){
 try{
   const source=clone(job),p=checkedLaws(source,options);
   if(p.status!=='matched')return p;
   const proposed=sketch===undefined?synthesizeEpistemicOpenAssembly(p.project.job,options):
     synthesizeOpenAssembly(p.project.job,sketch,options);
   if(!proposed.image)return proposed;
   const checks=checkOpenAssembly(p.direct.job,proposed.image,options);
   if(checks.status!=='verified-open-assembly')return unresolved('emitted controller not verified on direct original affine law',checks);
   const install=installOpenAssembly(p.direct.job,proposed.image,options);
   if(install.status!=='ready')return unresolved('direct original-law installation unavailable',{reason:install.reason});
   return {status:'connected-affine-synthesized',image:proposed.image,checks,
     lawInterpretations:{project:p.project.summary,direct:p.direct.summary}};
 }catch(e){return unresolved(e.message);}
}
function checkConnectedAffine(job,image,options={}){
 const d=elaborateConnectedAffine(job,{...options,method:'direct'});
 return d.status==='connected-affine-elaborated'?checkOpenAssembly(d.job,image,options):d;
}
function installConnectedAffine(job,image,options={}){
 const d=elaborateConnectedAffine(job,{...options,method:'direct'});
 return d.status==='connected-affine-elaborated'?installOpenAssembly(d.job,image,options):d;
}
export {connectionAnalysis,elaborateConnectedAffine,synthesizeConnectedAffine,checkConnectedAffine,installConnectedAffine};
