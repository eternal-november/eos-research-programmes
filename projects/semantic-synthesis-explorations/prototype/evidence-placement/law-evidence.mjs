// The supplied record is an explicit scoped world premise. Its metadata
// does not prove a physical calibration or create an operational read.
import {prepareRegionalLaw,checkRegionalProjection} from '../regional-evidence.mjs';
import {readFamily,offerTicket,same,exact,require,checked} from './source.mjs';

function context(m,ticket,recordId){
 const o=m.job.offers.find(x=>x.id===ticket?.id),r=m.job.records.find(x=>x.id===recordId);
 require(o&&same(ticket,offerTicket(m,o)),'different law subject, producer, revision, model context or query','unqualified-law-evidence');
 require(r&&r.offer===o.id&&r.producer===o.producer&&r.revision===o.revision&&r.context===m.context,
     'record belongs to a different query or qualified parameter context','unqualified-law-evidence');
 require(r.phase==='before-native','record is not available at the entry compilation cut','premature-law-evidence');
 require(exact(r.box,o.axes)&&o.axes.every(k=>{
    const i=r.box[k];return Array.isArray(i)&&i.length===2&&Object.keys(i).length===2&&
       i.every(Number.isSafeInteger)&&i[0]<=i[1];
 }), 'record does not supply the whole requested closed projection','unqualified-law-evidence');
 return {o,r};
}
// Direct finite reference meaning of this record. This is used by the
// independent native gate and likewise checks that equality is retained.
export function referenceRegion(m,ticket,id){
 const {o,r}=context(m,ticket,id);
 return m.original.filter(model=>o.axes.every(k=>{
    const v=m.scopes.get(model).values[k],bounds=r.box[k];return bounds[0]<=v&&v<=bounds[1];
 }));
}
function verifyOmission(m,o,r,item){
 if(!exact(item,['model','axis','path','weights'])||!m.scopes.has(item.model)||!o.axes.includes(item.axis)||
     !['L','R'].includes(item.path))return false;
 const v=m.scopes.get(item.model).values[item.axis];
 const boundary=o.axes.map(a=>a===item.axis?'1':'0');
 const leaf=()=>({outcome:{label:'included',patch:{}}});
 const L=prepareRegionalLaw({variables:o.axes,cover:{normal:boundary,bound:String(v),le:leaf(),ge:leaf()}},
    o.axes,()=>{});
 // The selected closed leaf CONTAINS this finite point. To rule the
 // point out the checked regional contradiction must rule out the leaf.
 return checkRegionalProjection(L,{inputs:o.axes.map(a=>[a,r.box[a]]),outputs:[]},
    {status:'certified-cover',exclude:[{path:item.path,weights:item.weights}]})?.length===1;
}
export function checkReduction(m,proof){
 require(exact(proof,['ticket','record','exclude'])&&Array.isArray(proof.exclude)&&
   proof.exclude.length===Object.keys(proof.exclude).length,'malformed law evidence certificate','unqualified-law-evidence');
 const {o,r}=context(m,proof.ticket,proof.record);
 const removed=new Set();
 for(const x of proof.exclude){
   require(verifyOmission(m,o,r,x)&&!removed.has(x.model),'unproved or ambiguous exclusion from law scope','invalid-law-evidence-proof');
   removed.add(x.model);
 }
 const accepted=m.original.filter(a=>!removed.has(a));
 require(same(accepted,referenceRegion(m,proof.ticket,proof.record)),
    'exact finite narrowing requires a witness for every ruled-out binding','incomplete-law-evidence-proof');
 require(accepted.length>0,'qualified record contradicts original joint admissibility','inconsistent-law-evidence');
 return accepted;
}
// Simple proof proposer used in conformance. A provider could submit
// other exact nonnegative coefficients; never gets to pick the policy.
export function proposeRegionEvidence(job,ticket,record){
 return checked(()=>{
    const m=readFamily(job),{o,r}=context(m,ticket,record),exclude=[];
    for(const model of m.original){
      const theta=m.scopes.get(model).values;
      const axis=o.axes.find(k=>theta[k]<r.box[k][0]||theta[k]>r.box[k][1]);
      if(axis===undefined)continue;
      const below=theta[axis]<r.box[axis][0],i=o.axes.indexOf(axis);
      const ws=Array(2*o.axes.length+1).fill('0');
      ws[2*i+(below?1:0)]='1';ws[ws.length-1]='1';
      exclude.push({model,axis,path:below?'L':'R',weights:ws});
    }
    return {status:'scope-proof-proposed',proof:{ticket,record,exclude}};
 });
}
