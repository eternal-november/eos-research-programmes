// Exact relational composition and two distinct projection algorithms.
import {add,cmp,div,mul,neg,one,rational,show,zero} from '../rational.mjs';
import {CONST,exact,need,R,setRow,stable,rowComparator,unset} from './source.mjs';
const CAP='open-affine-differential-capability/v1';
const dot=(a,b)=>a.reduce((s,x,i)=>add(s,mul(x,b[i])),zero);
const namesIn=rs=>[...new Set(rs.flatMap(r=>[...r.keys()]))].sort(rowComparator);
export const encode=rs=>rs.map(r=>Object.fromEntries([...r].sort(([a],[b])=>rowComparator(a,b)).map(([k,p])=>[k,show(p)])));
const scalar=(r,c)=>new Map([...r].map(([k,p])=>[k,mul(p,c)]));
function plus(r,s,c){
 const out=new Map(r);for(const [k,p] of s)setRow(out,k,mul(p,c));return out;
}
function meter(work){
 let left=work?.budget??650_000;
 need(Number.isSafeInteger(left)&&left>0,'invalid rational assembly budget');
 return (n=1)=>{if((left-=n)<0)unset('connected-elaboration-unresolved','exact native algebra budget exhausted');};
}
// Elaboration works locally on sparse equality presentations. Retaining
// pivot equalities for outputs rather than deleting them exposes the map.
function sparse(rs,cols,remove,tick){
 let active=rs.map(r=>new Map(r)),kept=[];
 for(const c of cols){
    tick(active.length+kept.length+1);
    const j=active.findIndex(r=>r.has(c));if(j<0)continue;
    const r=active.splice(j,1)[0],p=scalar(r,div(one,r.get(c)));
    active=active.map(a=>a.has(c)?plus(a,p,neg(a.get(c))):a);
    if(!remove){kept=kept.map(([k,a])=>[k,a.has(c)?plus(a,p,neg(a.get(c))):a]);kept.push([c,p]);}
 }
 return {rows:active.filter(r=>r.size),pivots:new Map(kept)};
}
function gcd(a,b){
 a=a<0n?-a:a;b=b<0n?-b:b;
 while(b)[a,b]=[b,a%b];return a;
}
const canonical=v=>{
 const d=v.reduce(gcd,0n);const q=v.find(x=>x!==0n);
 return !d?v:v.map(x=>x/(q<0n?-d:d));
};
// Original-law comparator: full augmented integer matrix, fraction-free
// cross multiplication and integer primitive-row normalization. No
// component summaries, sparse pivot code, or proposed flow appear here.
function integer(rs,cols,remove,tick){
 const keys=[...new Set([...cols,...namesIn(rs)])], pos=new Map(keys.map((k,i)=>[k,i]));
 let a=rs.map(r=>{
    const s=keys.map(k=>r.get(k)??zero);
    const den=s.reduce((v,p)=>v*(p.d/gcd(v,p.d)),1n);
    return canonical(s.map(p=>p.n*(den/p.d)));
 }),keep=[];
 for(const name of cols){
    const i=pos.get(name);tick(a.length+keep.length+1);
    const j=a.findIndex(r=>r[i]!==0n);if(j<0)continue;
    const p=a.splice(j,1)[0];
    const eliminate=v=>v[i]===0n?v:canonical(v.map((q,k)=>q*p[i]-v[i]*p[k]));
    tick(keys.length*(a.length+keep.length));
    a=a.map(eliminate);
    if(!remove){keep=keep.map(([k,v])=>[k,eliminate(v)]);keep.push([name,p]);}
 }
 const unpack=v=>new Map(v.flatMap((q,i)=>q===0n?[]:[[keys[i],rational(q,1n)]]));
 return {rows:a.filter(r=>r.some(q=>q!==0n)).map(unpack),
   pivots:new Map(keep.map(([k,v])=>[k,unpack(v)]))};
}
function canonicalSpace(rs,tick){
 const cols=namesIn(rs);
 const n=integer(rs,cols,false,tick);
 return stable(encode([...n.pivots.values()].map(x=>scalar(x,div(one,[...x.values()][0])))));
}
const decode=(r,allowed)=>{
 need(r&&typeof r==='object'&&!Array.isArray(r)&&Object.keys(r).every(k=>allowed.has(k)),'capability introduced a hidden or foreign field');
 return new Map(Object.entries(r).map(([k,v])=>[k,R(v)]).filter(([,p])=>p.n));
};
export function localCaps(d,opt){
 const tick=meter(opt);
 return {format:CAP,components:Object.fromEntries(d.components.map(c=>[c.id,{
    component:c.digest,relation:encode(sparse(c.rows,c.hidden,true,tick).rows)
 }]))};
}
function validCaps(d,caps,tick){
 need(exact(caps,['format','components'])&&caps.format===CAP&&exact(caps.components,d.components.map(c=>c.id)),'invalid local capability set');
 return d.components.flatMap(c=>{
    const p=caps.components[c.id];
    need(exact(p,['component','relation'])&&p.component===c.digest&&Array.isArray(p.relation),
      'stale or absent local capability for '+c.id);
    const allowed=new Set([...d.all.filter(k=>k.startsWith(c.id+'.')&&!c.hidden.includes(k)),CONST]);
    const rows=p.relation.map(r=>decode(r,allowed)), ref=integer(c.rows,c.hidden,true,tick).rows;
    need(canonicalSpace(rows,tick)===canonicalSpace(ref,tick),'reusable component projection differs on original local law '+c.id);
    return rows;
 });
}
function substitute(r,held){
 const a=new Map(r);
 for(const [k,p] of held)if(a.has(k)){setRow(a,CONST,mul(a.get(k),p));a.delete(k);}
 return a;
}
export function laws(d,which,options,caps){
 const tick=meter(options), requested=[...d.rates,...d.wanted], args=[...d.state,...d.disturbances];
 const kept=new Set([...requested,...args,CONST]);
 // Later contexts may change only wires or held declarations. Every port,
 // differential state and derivative survives each component projection.
 const direct=which==='original';
 const local=direct?d.components.flatMap(c=>c.rows):validCaps(d,caps??localCaps(d,options),tick);
 const all=[...local,...d.wires], alg=(direct?integer:sparse);
 const mk=(name,q)=>{
    const flat=all.map(r=>substitute(r,q.held));
    const hidden=namesIn(flat).filter(k=>!kept.has(k));
    const Q=alg(flat,hidden,true,tick), A=alg(Q.rows,requested,false,tick);
    // Exact totality on all differential coordinates and the authored
    // convex hull in this mode. No outer reasoning weakens these equations.
    for(const r of A.rows){
       for(const [i,w] of q.vertices.entries()){
          const c=add(r.get(CONST)??zero,dot(d.disturbances.map(k=>r.get(k)??zero),w));
          const k=d.state.find(k=>r.has(k));
          if(c.n||k){
             const x=Object.fromEntries(d.state.map(j=>[j,j===k&&!c.n?'1':'0']));
             unset('inconsistent-on-declared-execution-scope',
                 'connected law lacks a realization on the claimed held domain',
                 {mode:name,state:x,disturbanceVertex:i,originalConsequence:encode([r])[0]});
          }
       }
    }
    if(A.pivots.size!==requested.length){
       const free=requested.find(k=>!A.pivots.has(k));
       const delta=Object.fromEntries(requested.map(k=>{
          const p=A.pivots.get(k);
          return [k,show(k===free?one:p?neg(div(p.get(free)??zero,p.get(k))):zero)];
       }));
       unset('ambiguous-connected-execution',
            'the consistent constraint permits different retained derivatives or outputs',
            {mode:name,missingUnique:free,delta});
    }
    const functions=Object.fromEntries(requested.map(k=>{
       const r=A.pivots.get(k),p=neg(div(one,r.get(k)));
       return [k,{a:d.state.map(x=>mul(r.get(x)??zero,p)),
          c:q.vertices.map(w=>mul(add(r.get(CONST)??zero,dot(d.disturbances.map(k=>r.get(k)??zero),w)),p))}];
    }));
    return {functions};
 };
 return Object.fromEntries(Object.entries(d.modes).map(([k,q])=>[k,mk(k,q)]));
}
// Expose deterministic basis tools over finite rational vector spaces.
export const vadd=(a,b)=>a.map((x,i)=>add(x,b[i]));
export const vsub=(a,b)=>a.map((x,i)=>add(x,neg(b[i])));
export const mv=(A,b)=>A.map(a=>dot(a,b));
export const mm=(A,B)=>A.map(a=>B[0].map((_,j)=>dot(a,B.map(b=>b[j]))));
export const eye=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?one:zero));
export function coordinateBasis(required,basis){
 const n=basis.length,sel=[],piv=new Map();
 const add=(k,row)=>{
    let p=row.slice();
    for(const [i,r] of piv)if(p[i].n)p=p.map((x,j)=>add(x,neg(mul(p[i],r[j]))));
    const i=p.findIndex(x=>x.n!==0n);if(i<0)return false;
    piv.set(i,p.map(x=>div(x,p[i])));sel.push(k);return true;
 };
 for(const [k,row] of required)if(!add(k,row))
    unset('unsupported-native-observation-chart','sampled target needs independent affine observation axes',{output:k});
 for(const [k,row] of basis)if(sel.length<n)add(k,row);
 need(sel.length===n,'failed to complete state coordinate basis');return sel;
}
export function inverse(A){
 const n=A.length,M=A.map((a,i)=>[...a,...eye(n)[i]]);
 for(let i=0;i<n;i++){
    const j=M.findIndex((r,k)=>k>=i&&r[i].n!==0n);need(j>=0,'singular native coordinate change');
    [M[i],M[j]]=[M[j],M[i]];const p=M[i][i];M[i]=M[i].map(x=>div(x,p));
    for(let k=0;k<n;k++)if(k!==i){
       const a=M[k][i];M[k]=M[k].map((x,l)=>add(x,neg(mul(a,M[i][l]))));
    }
 }
 return M.map(r=>r.slice(n));
}
export function range(row,offset,box){
 const b=[offset,offset];for(const [i,v] of row.entries()){
    const a=mul(v,box[i][0]),c=mul(v,box[i][1]);
    b[0]=add(b[0],cmp(a,c)<=0n?a:c);b[1]=add(b[1],cmp(a,c)<=0n?c:a);
 }return b;
}
