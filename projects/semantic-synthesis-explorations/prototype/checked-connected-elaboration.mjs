import {createHash} from 'node:crypto';
import {elaborateConnectedAffine} from './connected-affine.mjs';
import {elaborateStochasticConnected} from './stochastic-connected-affine.mjs';

const format='checked-connected-law/v1';
const rec=x=>x!==null&&typeof x==='object'&&!Array.isArray(x);
const exact=(x,ks)=>rec(x)&&Object.keys(x).length===ks.length&&ks.every(k=>Object.hasOwn(x,k));
const clone=structuredClone;
function stable(x){
 if(typeof x==='bigint')return String(x); // Native exact mass fields on the wire.
 if(x===null||typeof x==='string'||typeof x==='boolean'||typeof x==='number'&&Number.isFinite(x))return x;
 if(Array.isArray(x))return Array.from(x,stable);
 if(rec(x)&&[Object.prototype,null].includes(Object.getPrototypeOf(x)))
   return Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]));
 throw Error('the source-law interchange accepts closed data only');
}
const digest=x=>createHash('sha256').update(JSON.stringify(stable(x))).digest('hex');
function interpret(source,options){
 if(source.kind==='connected-affine-open-assembly'){
   const r=elaborateConnectedAffine(source,options);
   return r.status==='connected-affine-elaborated'?{status:'interpreted',law:r.job,witness:r.bindingWitness}:r;
 }
 if(source.kind==='stochastic-connected-affine'){
   const r=elaborateStochasticConnected(source,options);
   return r.status==='stochastic-connected-elaborated'?{status:'interpreted',law:r.input,witness:r.bindingWitness}:r;
 }
 return {status:'unsupported-connected-law-source'};
}
const rejected=reason=>({status:'invalid-connected-law-witness',reason});

// The exporter is a proposer. A recipient can check the exact same law
// using only the original source and the serialized artifact.
function proposeConnectedLaw(source,options={}){
 try{
   const s=clone(source),p=interpret(s,{...options,method:'project'});
   if(p.status!=='interpreted')return p;
   return {status:'proposed-connected-law',artifact:{format,source:digest(s),
     bindings:p.witness,law:stable(p.law)}};
 }catch(e){return rejected(e.message);}
}
function checkConnectedLaw(source,artifact,options={}){
 try{
   const s=clone(source),a=clone(artifact);
   if(!exact(a,['format','source','bindings','law'])||a.format!==format||a.source!==digest(s))
     return rejected('law artifact does not bind this exact authored source');
   if(!rec(a.bindings))return rejected('an explicit binding derivation is required');
   // No producer replay or equality search: use the proposed forest and
   // the original direct equations at the checked reconstructed boundary.
   const d=interpret(s,{...options,method:'direct',bindingWitness:a.bindings});
   if(d.status!=='interpreted')return d;
   if(JSON.stringify(stable(a.law))!==JSON.stringify(stable(d.law)))return rejected('law does not equal the direct interpretation of the checked binding');
   return {status:'verified-connected-law',law:d.law};
 }catch(e){return rejected(e.message);}
}
export {proposeConnectedLaw,checkConnectedLaw};
