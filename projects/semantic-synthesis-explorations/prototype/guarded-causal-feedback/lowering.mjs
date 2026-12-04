// A staged op produces a derived full Markov table for the existing finite
// stack. It neither asks for a global table nor inspects the eventual image.
import {checked,readSource,stateCell,delayCell,require,meter,digest} from './source.mjs';
const q=(c,p)=>c+'.'+p;
function topo(outs,reverse){
 const keep=new Set(outs.keys()), order=[];
 while(keep.size){
   const layer=[...keep].filter(x=>outs.get(x).deps.every(y=>!keep.has(y))).sort();
   require(layer.length>0,'current dependencies do not admit a causal order','unresolved-instantaneous-feedback');
   for(const at of reverse?layer.reverse():layer){keep.delete(at);order.push(at);}
 }
 return order;
}
function assemble(m,reverse){
 const order=topo(m.outs,reverse);
 return (x,op,atom)=>{
   const sig=new Map(),args=m.W.commands[op],d=atom.values;
   const get=([how,a,b])=>how==='port'?sig.get(q(a,b)):
      how==='delay'?x[delayCell(a)]:how==='command'?args[a]:d[a];
   const ctx=c=>({old:k=>x[stateCell(c,k)],input:k=>get(m.wires.get(q(c,k)))});
   for(const at of order){const u=m.outs.get(at);sig.set(at,u.run(ctx(u.c)));}
   const patch={};
   for(const [c,C] of m.components)for(const [l,f] of Object.entries(C.next))patch[stateCell(c,l)]=f(ctx(c));
   for(const [id,R] of m.regs)patch[delayCell(id)]=get(R.source);
   return {label:get(m.W.report),patch};
 };
}
export function lowerFeedback(job,{reverseTies=false,budget}={}){
 return checked(()=>{
   const m=readSource(job),tick=meter(budget),read=assemble(m,reverseTies);
   const names=Object.keys(m.cells).sort(),scope=digest(job);
   function* states(i,x){
     if(i===names.length){yield x;return;}
     const f=names[i];for(const v of m.sorts[m.cells[f]])yield* states(i+1,{...x,[f]:v});
   }
   const ops=Object.keys(m.W.commands).sort();
   const commands=Object.fromEntries(ops.map(op=>{
      const cases=[];
      for(const x of states(0,{})){
         const masses=new Map();
         for(const a of m.atoms){
           tick();
           const r=read(x,op,a),k=JSON.stringify([r.label,names.map(l=>r.patch[l])]);
           const next=masses.get(k);
           if(next)next.mass+=a.m;else masses.set(k,{...r,mass:a.m});
         }
         cases.push({when:x,outcomes:[...masses.values()].map(a=>({...a,mass:String(a.mass)}))});
      }
      return [op,{read:m.cells,write:m.cells,scale:String(m.scale),cases}];
   }));
   const factor=m.scale**BigInt(m.menus.length);
   const slot=['initial','mission',...ops.flatMap(op=>['world:'+op,'target:'+op])];
   return {status:'derived-feedback-world',factor,job:{
     worldDescription:{semantics:'weighted',sorts:m.sorts,cells:m.cells,
       modules:{feedback:commands},bind:{feedback:Object.fromEntries(names.map(k=>[k,k]))},
       sync:Object.fromEntries(ops.map(op=>[op,{with:[['feedback',op]],report:'feedback'}]))},
     specification:{...job.specification,floors:job.specification.floors.map(w=>String(BigInt(w)*factor))},
     target:job.target,semantics:'weighted',interpretation:'exact',
     initial:m.initial.map(a=>({...a,w:a.w*factor})),
     premises:Object.fromEntries(slot.map(k=>[k,'supplied-feedback/'+scope+'/'+k]))
   }};
 });
}
