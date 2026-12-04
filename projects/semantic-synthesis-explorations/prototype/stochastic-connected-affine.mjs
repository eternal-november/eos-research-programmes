import {createHash} from 'node:crypto';
import {connectionAnalysis} from './connected-affine.mjs';
import {buildChecked,checkProposedImage,checkInstalled} from './verify-installed.mjs';
import {installStream} from './installed-stream.mjs';

const kind='stochastic-connected-affine',authority='full-state-after-command';
const rec=x=>x!==null&&typeof x==='object'&&!Array.isArray(x);
const exact=(x,ks)=>rec(x)&&Object.keys(x).length===ks.length&&ks.every(k=>Object.hasOwn(x,k));
const names=x=>Array.isArray(x)&&Array.from(x).every(k=>typeof k==='string'&&k.length>0)&&
 new Set(x).size===x.length;
const positive=x=>typeof x==='string'&&x.length<=128&&/^[1-9][0-9]*$/.test(x);
const J=x=>JSON.stringify(x,(_,v)=>typeof v==='bigint'?String(v):v);
const digest=x=>createHash('sha256').update(J(x)).digest('hex');
const clone=structuredClone;
const problem=(status,reason,detail)=>({status,reason,...(detail?{detail}:{})});
const unresolved=(reason,detail)=>problem('stochastic-connected-unresolved',reason,detail);
function require(ok,status,reason,detail){
 if(!ok)throw Object.assign(Error(reason),{status,detail});
}
const invalid=(ok,reason,detail)=>require(ok,'invalid-stochastic-connected-source',reason,detail);
function typedLottery(p,m,name,charge){
 invalid(exact(p,['given','draws','scale','cases'])&&names(p.given)&&
   p.given.every(n=>m.cells.has(n))&&rec(p.draws)&&positive(p.scale)&&Array.isArray(p.cases),
   'lottery requires typed conditioning cells, joint draw declarations, positive mass scale and cases',{primitive:name});
 const given=p.given.slice().sort(), bindings=new Map(Object.entries(p.draws));
 invalid([...bindings].every(([k,d])=>k.length>0&&!m.cells.has(k)&&
   exact(d,['sort','port'])&&m.sorts.has(d.sort)),
   'fresh draw bindings must have their own names, typed finite sorts and authored ports',{primitive:name});
 const keys=[...bindings.keys()].sort(),cases=new Map(),total=BigInt(p.scale);
 const inCell=(n,v)=>m.sorts.get(m.cells.get(n)).values.includes(v);
 const inDraw=(n,v)=>m.sorts.get(bindings.get(n).sort).values.includes(v);
 for(const c of p.cases){
   charge(1+given.length);
   invalid(exact(c,['when','atoms'])&&exact(c.when,given)&&given.every(n=>inCell(n,c.when[n]))&&
     Array.isArray(c.atoms)&&c.atoms.length>0,'invalid conditional lottery row',{primitive:name});
   const selector=J(given.map(n=>c.when[n]));
   invalid(!cases.has(selector),'duplicate conditional lottery row',{primitive:name,when:c.when});
   let count=0n;
   const atoms=Array.from(c.atoms,a=>{
     charge(1+keys.length);
     invalid(exact(a,['draw','mass'])&&exact(a.draw,keys)&&positive(a.mass)&&keys.every(n=>inDraw(n,a.draw[n])),
       'each positive atom must supply an entire typed joint draw, not marginals',{primitive:name,when:c.when});
     const mass=BigInt(a.mass);count+=mass;
     return {draw:a.draw,mass};
   });
   invalid(count===total,'conditional lottery does not have its authored total mass',{primitive:name,when:c.when});
   cases.set(selector,atoms);
 }
 return {given,bindings,cases,total};
}

function elaborateStochasticConnected(source,{method='project',...options}={}){
 try{
   const s=clone(source);
   invalid(exact(s,['kind','world','uncertainty','initial','target','specification'])&&s.kind===kind,
     'expected a stochastic connected affine source');
   const u=s.uncertainty;
   invalid(exact(u,['authority','persistent','menus','lotteries'])&&typeof u.authority==='string'&&
     names(u.persistent)&&rec(u.menus)&&rec(u.lotteries),
     'declare persistent registers and lottery authority');
   require(u.authority===authority,'stochastic-connected-unresolved',
     'no connected interpretation for this lottery authority order',{authority:u.authority});
   const a=connectionAnalysis(s.world,{...options,method}),{m}=a;
   const ops=Object.keys(m.w.operations), commands=Object.keys(u.menus),used=new Set(commands.flatMap(c=>Array.isArray(u.menus[c])?u.menus[c]:[]));
   invalid(ops.length>0&&exact(u.lotteries,ops)&&ops.every(n=>used.has(n)&&n!=='__proto__')&&
     commands.length>0&&commands.length<=32&&commands.every(n=>n!=='__proto__'&&names(u.menus[n])&&
       u.menus[n].length>0&&u.menus[n].length<=32&&u.menus[n].every(k=>Object.hasOwn(u.lotteries,k))),
     'one explicit authored whole lottery per primitive and nonempty explicit command menus required');
   invalid(u.persistent.every(n=>m.cells.has(n)),'persistent parameter must be a declared retained register');
   invalid(rec(s.target)&&Array.isArray(s.target.ports)&&exact(s.target.delivered,commands),
     'expected original command ports and deterministic qualified delivery');
   require(exact(s.target,['ports','delivered']),'stochastic-connected-unresolved',
     'the supplied target needs an additional native interaction interpretation');
   invalid(Array.isArray(s.specification?.floors)&&s.specification.floors.length>0,'missing authored mass-score objectives');
   const cellNames=[...m.cells.keys()],scenarios=s.specification.floors.map(()=>0n);
   invalid(Array.isArray(s.initial)&&s.initial.length>0,'missing initial joint binding law');
   const initial=Array.from(s.initial,i=>{
     a.charge(1+cellNames.length);
     invalid(exact(i,['x','g','w'])&&exact(i.x,cellNames)&&cellNames.every(n=>m.sorts.get(m.cells.get(n)).values.includes(i.x[n]))&&
       Number.isSafeInteger(i.g)&&i.g>=0&&i.g<scenarios.length&&positive(i.w),
       'initial positive mass must bind the complete typed persistent state jointly');
     const w=BigInt(i.w);scenarios[i.g]+=w;
     return {x:i.x,g:i.g,w};
   });
   invalid(scenarios.every(w=>w>0n),'each scenario needs its own nonempty initial law');
   let positiveAtoms=0;
   const modules=Object.fromEntries(ops.map(name=>{
     const op=m.w.operations[name];
     invalid(rec(op)&&['functional','demonic-support'].includes(op.behavior),
       'declare a valid affine boundary modality',{primitive:name});
     require(op.behavior==='functional','stochastic-connected-unresolved',
       'weighted connected support requires a separate authority or selection law for demonic boundary outcomes',{primitive:name});
     invalid(rec(op.write)&&u.persistent.every(f=>!Object.hasOwn(op.write,f)),
       'a persistent parameter cannot be written by a primitive',{primitive:name});
     const l=typedLottery(u.lotteries[name],m,name,a.charge);
     const p=a.prepare(name,l.bindings),names=[...new Set([...l.given,...p.reads.map(t=>t.n)])].sort(),rows=[];
     a.product(names.map(n=>m.sorts.get(m.cells.get(n)).values),entry=>{
       const when=Object.fromEntries(names.map((n,i)=>[n,entry[i]]));
       if(p.disabled(when)){rows.push({when,disabled:true});return;}
       const atoms=l.cases.get(J(l.given.map(n=>when[n])));
       require(atoms,'stochastic-connected-unresolved','missing conditional joint law at an admitted entry',{primitive:name,when});
       const outcomes=new Map();
       for(const {draw,mass} of atoms){
         a.charge();positiveAtoms++;
         let a0;
         try{a0=p.outcomes(when,draw);}
         catch(e){
           if(['inconsistent-affine-connection','no-typed-affine-boundary','underdetermined-affine-boundary'].includes(e.status))
             require(false,'unrealizable-connected-positive-atom',
               'positive supplied mass has no single qualified exposed realization; it cannot be removed or renormalized',
               {reason:e.status,primitive:name,when,draw,mass:String(mass),...(e.detail?.alternatives?{alternatives:e.detail.alternatives}:{})});
           throw e;
         }
         require(a0.length===1,'stochastic-connected-unresolved','functional boundary did not return exactly one outcome');
         const hit=a0[0],k=J(hit),prior=outcomes.get(k);
         outcomes.set(k,{...hit,mass:(prior?.mass??0n)+mass});
       }
       const push=[...outcomes.values()].map(o=>({...o,mass:String(o.mass)}));
       require(push.reduce((w,r)=>w+BigInt(r.mass),0n)===l.total,'stochastic-connected-unresolved',
         'pushforward changed total mass');
       rows.push({when,outcomes:push});
     });
     return [name,{read:Object.fromEntries(names.map(n=>[n,m.cells.get(n)])),
       write:Object.fromEntries(p.writes.map(t=>[t.n,t.sort])),scale:String(l.total),cases:rows}];
   }));
   const plant={semantics:'weighted',sorts:Object.fromEntries([...m.sorts].map(([k,t])=>[k,t.values])),
     cells:Object.fromEntries(m.cells),modules:{Connected:modules},
     bind:{Connected:Object.fromEntries([...m.cells].map(([c])=>[c,c]))},
     sync:Object.fromEntries(ops.map(name=>[name,{with:[['Connected',name]],report:'Connected'}]))};
   const stamp=digest(s),premises=Object.fromEntries(['initial','mission',
     ...commands.flatMap(c=>['world:'+c,'target:'+c])].map(k=>[k,'connected-stochastic:'+stamp+':'+k]));
   return {status:'stochastic-connected-elaborated',input:{semantics:'weighted',interpretation:'exact',
     worldDescription:{kind:'stochastic-authority',authority,plant,menus:u.menus},
     specification:s.specification,target:s.target,initial,premises},bindingWitness:a.bindingWitness,summary:{method,...a.metrics,positiveAtoms}};
 }catch(e){
   if(e.status==='invalid-affine-source')return problem('invalid-stochastic-connected-source',e.message,e.detail);
   if(e.status==='connected-affine-unresolved'||!e.status)return unresolved(e.message,e.detail);
   return problem(e.status,e.message,e.detail);
 }
}

function compileStochasticConnected(source,options={}){
 try{
   const s=clone(source),p=elaborateStochasticConnected(s,{...options,method:'project'}),
     d=elaborateStochasticConnected(s,{...options,method:'direct',bindingWitness:options.bindingWitness??p.bindingWitness});
   if(p.status!=='stochastic-connected-elaborated'||d.status!=='stochastic-connected-elaborated')
     return J(p)===J(d)?p:unresolved('projection and direct equations did not establish the same source judgment',
       {project:p,direct:d});
   if(J(p.input)!==J(d.input))return unresolved('projected joint pushforward differs from direct original equations');
   const proposed=buildChecked(p.input);
   if(proposed.status!=='emitted')return proposed;
   const restored=checkProposedImage(d.input,proposed.image);
   if(restored.status!=='emitted')return unresolved('original equations did not verify the proposed executable',restored);
   const checked=checkInstalled(d.input,restored);
   if(checked.status!=='verified-relative-to-premises')return unresolved('original law did not verify the final image',checked);
   return {status:'stochastic-connected-synthesized',image:restored.image,value:checked.value,
     analysis:{project:p.summary,direct:d.summary}};
 }catch(e){return unresolved(e.message);}
}
function checkedStochasticConnected(source,image,options={}){
 const d=elaborateStochasticConnected(source,{...options,method:'direct'});
 if(d.status!=='stochastic-connected-elaborated')return d;
 return checkProposedImage(d.input,image);
}
function installStochasticConnected(source,image,options={}){
 const d=elaborateStochasticConnected(source,{...options,method:'direct'});
 if(d.status!=='stochastic-connected-elaborated')return d;
 const proof=checkProposedImage(d.input,image);
 return proof.status==='emitted'?installStream(d.input,proof):proof;
}
export {elaborateStochasticConnected,compileStochasticConnected,checkedStochasticConnected,installStochasticConnected};
