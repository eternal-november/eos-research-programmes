import {one,zero,add,neg,rational,show,parseRat,cmp} from '../rational.mjs';
import {hullMembership} from '../rational-hull.mjs';
import {certificateOfEmpty,checkEmptyCertificate,linearBudget} from '../linear-projection.mjs';
import {digest} from './transport.mjs';
const need=(p,s)=>{if(!p)throw Error(s);};
const pick=(x,keys)=>keys.map(k=>x[k]);
function constraints(presentation){
 const {cells,faces}=presentation;need(cells&&typeof cells==='object'&&Array.isArray(faces)&&faces.length,'finite marginal presentation required');
 let assignments=[{}];for(const [k,vs] of Object.entries(cells)){
 need(Array.isArray(vs)&&vs.length&&new Set(vs.map(v=>JSON.stringify(v))).size===vs.length&&vs.every(v=>typeof v==='boolean'||typeof v==='string'||Number.isSafeInteger(v)),'invalid finite cell domain');
 need(assignments.length*vs.length<=128,'amalgamation carrier budget');assignments=assignments.flatMap(x=>vs.map(v=>({...x,[k]:v})));}
 const coordinates=[],point=[];
 for(const face of faces){
 need(Array.isArray(face.coordinates)&&face.coordinates.length&&new Set(face.coordinates).size===face.coordinates.length&&face.coordinates.every(k=>Object.hasOwn(cells,k)),'invalid shared face');
 need(Array.isArray(face.weights)&&face.weights.length,'missing local joint law');const seen=new Set();let total=zero;
 for(const r of face.weights){const p=parseRat(r.mass);need(p&&p.n>=0n&&Array.isArray(r.values)&&r.values.length===face.coordinates.length&&r.values.every((v,i)=>cells[face.coordinates[i]].includes(v)),'invalid marginal coefficient');const k=JSON.stringify(r.values);need(!seen.has(k),'duplicate marginal atom');seen.add(k);total=add(total,p);}
 need(cmp(total,one)===0n,'unnormalized local law');
 const points=[...new Set(assignments.map(x=>JSON.stringify(pick(x,face.coordinates))))].sort();
 for(const k of points){coordinates.push(x=>JSON.stringify(pick(x,face.coordinates))===k);point.push(parseRat(face.weights.find(r=>JSON.stringify(r.values)===k)?.mass??'0'));}
 }
 const vertices=assignments.map(x=>coordinates.map(f=>f(x)?one:zero));
 const rows=[];
 for(const [i,p] of point.entries()){const a=new Map(vertices.flatMap((v,j)=>v[i].n?[[String(j),one]]:[]));rows.push({a,b:p,strict:false},{a:new Map([...a].map(([k,v])=>[k,neg(v)])),b:neg(p),strict:false});}
 rows.push({a:new Map(assignments.map((_,i)=>[String(i),one])),b:one,strict:false},{a:new Map(assignments.map((_,i)=>[String(i),neg(one)])),b:neg(one),strict:false});
 assignments.forEach((_,i)=>rows.push({a:new Map([[String(i),neg(one)]]),b:zero,strict:false}));
 return {assignments,vertices,point,rows};
}
function proposeAmalgamation(presentation){
 try{const p=constraints(presentation),zeros=p.point.flatMap((q,i)=>q.n===0n?[i]:[]),live=p.vertices.flatMap((v,j)=>zeros.every(i=>v[i].n===0n)?[j]:[]);
 // Positivity makes a zero marginal force every contributing atom to zero.
 // This is a general support-face rule, not a parity-specific shortcut.
 if(!live.length){
   const contradiction=zeros.map(i=>[2*i,'1']);
   p.vertices.forEach((v,j)=>{const count=zeros.filter(i=>v[i].n!==0n).length;if(count>1)contradiction.push([2*p.point.length+2+j,String(count-1)]);});
   contradiction.push([2*p.point.length+1,'1']);
   return {status:'incompatible-expansions',presentation:digest(presentation),contradiction};
 }
 const found=hullMembership(live.map(j=>p.vertices[j]),p.point,{remaining:200000});
 if(found.status==='inside-hull')found.columns=found.columns.map(j=>live[j]);
 if(found.status==='inside-hull')return {status:'compatible-expansion-candidate',presentation:digest(presentation),weights:p.assignments.map((_,i)=>{const j=found.columns.indexOf(i);return j<0?'0':show(found.weights[j]);}),residual:'coupling-selection-not-authorized-by-marginals'};
 const proof=certificateOfEmpty(p.rows,linearBudget(1000000));
 if(proof)return {status:'incompatible-expansions',presentation:digest(presentation),contradiction:proof};
 return {status:'amalgamation-unresolved',reason:found.status};
 }catch(e){return {status:'amalgamation-unresolved',reason:e.message};}
}
function checkAmalgamation(presentation,candidate){
 try{need(candidate?.presentation===digest(presentation),'wrong marginal presentation');const p=constraints(presentation);
 if(candidate.status==='incompatible-expansions')return checkEmptyCertificate(p.rows,candidate.contradiction)?{status:'checked-no-amalgamation'}:{status:'rejected-amalgamation',reason:'invalid separation certificate'};
 need(candidate.status==='compatible-expansion-candidate'&&candidate.weights?.length===p.assignments.length,'missing joint-law witness');
 const weights=candidate.weights.map(parseRat);need(weights.every(w=>w&&w.n>=0n)&&cmp(weights.reduce(add,zero),one)===0n,'invalid positive joint weights');
 for(let i=0;i<p.point.length;i++)need(cmp(weights.reduce((s,w,j)=>p.vertices[j][i].n?add(s,w):s,zero),p.point[i])===0n,'joint law does not restrict to a supplied face');
 return {status:'checked-compatible-expansion',joint:p.assignments.map((values,i)=>({values,mass:show(weights[i])})),residual:'actual-coupling-still-unspecified'};
 }catch(e){return {status:'rejected-amalgamation',reason:e.message};}
}
export {proposeAmalgamation,checkAmalgamation};
