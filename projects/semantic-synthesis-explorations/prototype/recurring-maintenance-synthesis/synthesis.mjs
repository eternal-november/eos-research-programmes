import {digest,exact,need,meter,PROGRAM,read,result,stable} from './source.mjs';
import {recurrentProduct} from './product.mjs';
import {checkOriginal,installOriginal} from './original.mjs';

const ARTIFACT='checked-recurrent-maintenance/v1';

// Standard imperfect-information sure-Büchi breakpoint construction.
// Derived source states stay attached to each hidden monitor phase. A
// winning controller reads neither the phase nor the obligation subset.
function arena(M,N,tick){
 const states=new Map(),memo=new Map(),rows=[],idx=new Map();
 let unresolved=0;
 function vertex(s,i){
    const k=stable([s,i]);
    if(!states.has(k))states.set(k,{s,i});
    return k;
 }
 function place(K,O){
    K=[...K].sort();O=[...O].sort();
    const k=stable([K,O]);if(idx.has(k))return idx.get(k);
    const i=rows.length;idx.set(k,i);rows.push({K,O,a:[]});return i;
 }
 function frontier(k,a){
    const key=stable([k,a]);
    if(memo.has(key))return memo.get(key);
    const {s,i}=states.get(k),out=[],vs=new Set();
    const todo=N.step(s,a).map(e=>({e,i,hit:false}));
    let bad=false,unknown=false;
    while(todo.length){
       tick();const {e,i,hit}=todo.pop();
       if(e.bad){bad=true;continue;}
       if(e.unknown){unknown=true;continue;}
       const progress=e.service===i, focus=progress?(i+1)%M.duties.length:i;
       const yes=hit||progress&&focus===0, q=vertex(e.next,focus);
       if(N.isOffered(e.next)){out.push({q,yes,view:e.next.view});continue;}
       const sign=stable([q,yes]);if(vs.has(sign))continue;vs.add(sign);
       for(const next of N.step(e.next,null))todo.push({e:next,i:focus,hit:yes});
    }
    const r={out,bad,unknown};memo.set(key,r);return r;
 }
 const entry=place(new Set(N.initial.map(s=>vertex(s,0))),new Set());
 for(let j=0;j<rows.length;j++){
    tick();const b=rows[j], active=new Set(b.O.length?b.O:b.K);
    for(const a of M.choices){
       const outcomes=b.K.map(k=>frontier(k,a));
       if(outcomes.some(e=>e.bad))continue;
       if(outcomes.some(e=>e.unknown)){unresolved++;continue;}
       const m=new Map();
       for(const [i,r] of outcomes.entries())for(const e of r.out){
          if(!m.has(e.view))m.set(e.view,{K:new Set(),O:new Set()});
          const o=m.get(e.view);o.K.add(e.q);
          if(!e.yes&&active.has(b.K[i]))o.O.add(e.q);
       }
       // No scheduler can silently loop here: between callbacks, there is
       // at most one timer, two commits, finitely many queued deliveries,
       // and only rank-decreasing guards. Permanent quiet is a losing edge.
       need(m.size>0,'native silent closure has no observation or explicit losing sink');
       b.a.push({a,next:[...m].sort(([a],[b])=>a<b?-1:a>b?1:0).map(([v,o])=>[v,place(o.K,o.O)])});
    }
 }
 return {entry,rows,unresolved,atoms:states.size};
}
const members=(a,S)=>a.next.every(([,j])=>S.has(j));
function solve(G,tick){
 let Z=new Set(G.rows.keys());
 for(;;){
    const Y=new Set(),choice=new Map();
    // Next step after a completed breakpoint is allowed to re-enter any
    // outer-winning state, not merely the same accepted belief.
    for(const i of Z){
       tick();const b=G.rows[i];
       if(!b.O.length){
          const a=b.a.find(m=>members(m,Z));
          if(a){Y.add(i);choice.set(i,a);}
       }
    }
    for(;;){
       const more=[];
       for(const i of Z)if(!Y.has(i)){
          tick();const a=G.rows[i].a.find(m=>members(m,Y));
          if(a)more.push([i,a]);
       }
       if(!more.length)break;
       for(const [i,a] of more){Y.add(i);choice.set(i,a);}
    }
    if(Y.size===Z.size)return choice;
    Z=Y;
 }
}
function emit(G,won){
 const indices=new Map(),todo=[],rows=[];
 function id(i){if(!indices.has(i)){indices.set(i,todo.length);todo.push(i);}return indices.get(i);}
 const initial=id(G.entry);
 for(let j=0;j<todo.length;j++){
    const a=won.get(todo[j]);need(a,'winning strategy lost closure');
    rows.push({act:a.a,on:Object.fromEntries(a.next.map(([view,j])=>[view,id(j)]))});
 }
 return {format:PROGRAM,role:'client',initial,rows};
}
export function compileRecurrent(source,opts){
 return result(()=>{
    const M=read(source),N=recurrentProduct(M),tick=meter(opts),G=arena(M,N,tick),winning=solve(G,tick);
    const stats={knowledge:G.rows.length,monitoredAtoms:G.atoms,productModes:N.modes(),unclosedActions:G.unresolved};
    if(!winning.has(G.entry))return {...stats,status:G.unresolved?'recurrent-unresolved':'no-sure-recurrent-policy-in-exact-profile',
         reason:G.unresolved?'some counterfactual native cuts lack an exact finite representation':
           'no observation-based strategy meets the original support and recurring-service law'};
    const program=emit(G,winning),native=checkOriginal(source,program,undefined,opts);
    if(native.status!=='original-recurrent-verified')return {status:'original-gate-refused',native};
    const artifact={format:ARTIFACT,source:digest(source),image:digest(program),program,witness:native.witness};
    return {...stats,status:'recurrent-compiled',artifact,
      originalCuts:native.cuts,originalTransitions:native.transitions,nativeGaps:native.gaps};
 });
}
function bound(source,a){
 need(exact(a,['format','source','image','program','witness'])&&a.format===ARTIFACT&&
    a.source===digest(source)&&a.image===digest(a.program),'stale recurrent source or executable');
}
export const checkRecurrent=(source,a,opts)=>result(()=>{
   bound(source,a);return checkOriginal(source,a.program,a.witness,opts);
 },'recurrent-witness-rejected');
export const installRecurrent=(source,a,opts)=>result(()=>{
   bound(source,a);return installOriginal(source,a.program,a.witness,opts);
 },'refused-before-dispatch');
