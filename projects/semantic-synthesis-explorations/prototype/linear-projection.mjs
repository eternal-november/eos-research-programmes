import {zero,one,neg,add,mul,div,cmp,abs,show,rational} from "./rational.mjs";

// This profile does not truncate an exact report because its numerator
// or denominator is longer than the scalar shortcut parser permits.
function parseLinearRat(text){
 if(typeof text!=="string"||!/^(-?[1-9][0-9]*|0)(\/[1-9][0-9]*)?$/.test(text))return null;
 const [n,d="1"]=text.split("/");
 return rational(BigInt(n),BigInt(d));
}
class LinearBudget extends Error {}
function linearBudget(max=100000){
 let left=max;
 return n=>{left-=n;if(left<0)throw new LinearBudget("linear arithmetic budget exhausted");};
}
function addAt(map,k,v){
 const t=add(map.get(k)??zero,v);
 if(t.n===0n)map.delete(k);else map.set(k,t);
}
function scaledSum(a,s,b,t){
 const out=new Map();
 for(const [k,v] of a)addAt(out,k,mul(s,v));
 for(const [k,v] of b)addAt(out,k,mul(t,v));
 return out;
}
// A row means a·v <= b, or a·v < b when strict. Never weaken a
// strict comparison or use nonlinear substitution for projection.
function combine(a,s,b,t){
 const out={a:scaledSum(a.a,s,b.a,t),b:add(mul(s,a.b),mul(t,b.b)),
   strict:s.n>0n&&a.strict||t.n>0n&&b.strict};
 if(a.w&&b.w)out.w=scaledSum(a.w,s,b.w,t);
 return out;
}
const contrad=r=>r.a.size===0&&(r.b.n<0n||r.b.n===0n&&r.strict);
function minimizeRows(rows){
 const result=new Map();
 for(const r of rows){
   if(!r.a.size){if(contrad(r))return [r];continue;}
   const sorted=[...r.a].sort(([a],[b])=>a<b?-1:a>b?1:0);
   const factor=div(one,abs(sorted[0][1]));
   const a=new Map(sorted.map(([k,p])=>[k,mul(p,factor)]));
   const key=JSON.stringify([...a].map(([k,p])=>[k,show(p)]));
   const scaled={...r,a,b:mul(r.b,factor),...(r.w?{w:new Map([...r.w].map(([i,w])=>[i,mul(factor,w)]))}:{})};
   const before=result.get(key);
   if(!before||cmp(scaled.b,before.b)<0n||cmp(scaled.b,before.b)===0n&&r.strict&&!before.strict)result.set(key,scaled);
 }
 for(const r of result.values()){
   const dual=JSON.stringify([...r.a].map(([k,p])=>[k,show(neg(p))]));
   const t=result.get(dual);
   if(t&&(add(r.b,t.b).n<0n||add(r.b,t.b).n===0n&&(r.strict||t.strict)))
     return [combine(r,one,t,one)];
 }
 return [...result.values()];
}
function eliminateRowSet(rows,v,tick){
 const lo=[], hi=[], rest=[];
 for(const r of rows){
   const c=r.a.get(v);
   if(!c||c.n===0n)rest.push(r);
   else if(c.n<0n)lo.push([r,c]);
   else hi.push([r,c]);
 }
 tick(rows.length+lo.length*hi.length);
 for(const [l,c] of lo)for(const [h,d] of hi)rest.push(combine(l,d,h,neg(c)));
 return minimizeRows(rest);
}
function removeSubsumed(branches,tick){
 const seen=new Set(),reduced=[];
 for(const rows of branches){
   if(!rows.length)return [[]];
   const keys=rows.map(r=>JSON.stringify([[...r.a].map(([k,p])=>[k,show(p)]),show(r.b),r.strict])).sort();
   const word=JSON.stringify(keys);
   if(!seen.has(word)){seen.add(word);reduced.push({rows,keys:new Set(keys)});}
 }
 const out=[];
 reduced.sort((a,b)=>a.keys.size-b.keys.size);
 for(const q of reduced){
   let matched=false;
   for(const p of out){
     tick(p.keys.size+1);
     if([...p.keys].every(k=>q.keys.has(k))){matched=true;break;}
   }
   if(!matched)out.push(q);
 }
 return out.map(q=>q.rows);
}
function project(dnf,vars,tick){
 return removeSubsumed(dnf.flatMap(source=>{
   let rows=minimizeRows(source);
   for(const v of vars){
     if(rows.some(contrad))return [];
     rows=eliminateRowSet(rows,v,tick);
   }
   return rows.some(contrad)?[]:[rows];
 }),tick);
}
function together(P,Q,tick){
 tick(P.length*Q.length);
 return removeSubsumed(P.flatMap(a=>Q.flatMap(b=>{
   const rows=minimizeRows([...a,...b]);
   return rows.some(contrad)?[]:[rows];
 })),tick);
}
const opposite=r=>({a:new Map([...r.a].map(([k,v])=>[k,neg(v)])),b:neg(r.b),strict:!r.strict});
function complement(P,tick){
 let out=[[]];
 for(const clause of P){
   if(!out.length)break;
   out=together(out,clause.map(r=>[opposite(r)]),tick);
 }
 return out;
}
function certificateOfEmpty(rows,tick){
 let active=minimizeRows(rows.map((r,i)=>({...r,w:new Map([[i,one]])})));
 const names=new Set(active.flatMap(r=>[...r.a.keys()]));
 while(names.size){
   const score=k=>{
     let p=0,n=0;
     for(const r of active){const sign=r.a.get(k)?.n??0n;if(sign<0n)n++;else if(sign>0n)p++;}
     return p*n;
   };
   tick(names.size*active.length);
   let v,low=Infinity;
   for(const k of names){const cost=score(k);if(cost<low){low=cost;v=k;}}
   names.delete(v);
   const fail=active.find(contrad);
   if(fail)return [...fail.w].map(([i,x])=>[i,show(x)]);
   active=eliminateRowSet(active,v,tick);
 }
 const fail=active.find(contrad);
 return fail?[...fail.w].map(([i,x])=>[i,show(x)]):null;
}
// This checker knows no projection or elimination algorithm. Every
// positive strict multiplier must refer to a strict source row.
function checkEmptyCertificate(rows,witness){
 try{
   if(!Array.isArray(witness)||!witness.length)return false;
   let b=zero,strict=false;const a=new Map(),seen=new Set();
   for(const pair of witness){
     if(!Array.isArray(pair)||pair.length!==2)return false;
     const [i,w]=pair,c=parseLinearRat(w);
     if(!Number.isSafeInteger(i)||!Object.hasOwn(rows,i)||seen.has(i)||!c||c.n<=0n)return false;
     seen.add(i);
     const r=rows[i];
     b=add(b,mul(c,r.b));strict||=r.strict;
     for(const [k,p] of r.a)addAt(a,k,mul(c,p));
   }
   return contrad({a,b,strict});
 }catch{return false;}
}
const value=(a,env)=>[...a].reduce((s,[k,p])=>{
 if(!env.has(k))throw Error("missing affine argument");
 return add(s,mul(p,env.get(k)));
},zero);
const holds=(rows,env)=>rows.every(r=>r.strict?cmp(value(r.a,env),r.b)<0n:cmp(value(r.a,env),r.b)<=0n);
export {parseLinearRat,LinearBudget,linearBudget,project,together,complement,certificateOfEmpty,checkEmptyCertificate,value,holds};
