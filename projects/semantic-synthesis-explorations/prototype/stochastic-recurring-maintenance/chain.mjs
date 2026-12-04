// Exact finite-chain algorithms. GTH state reduction computes the invariant
// occupation measure without subtracting nearly equal probabilities.
import {add,cmp,div,mul,show,zero} from '../interruptible-hybrid/source.mjs';
import {need,one,total} from './law.mjs';
export function bottom(nodes,tick){
 const m=nodes.length,reverse=Array.from({length:m},()=>[]),seen=new Set(),end=[];
 for(const [i,row] of nodes.entries())for(const e of row.edges)reverse[e.j].push(i);
 for(let i=0;i<m;i++)if(!seen.has(i)){
    const work=[[i,0]];seen.add(i);
    while(work.length){tick();
       const f=work.at(-1),es=nodes[f[0]].edges;
       if(f[1]===es.length){end.push(f[0]);work.pop();continue;}
       const j=es[f[1]++].j;if(!seen.has(j)){seen.add(j);work.push([j,0]);}
    }
 }
 const cls=Array(m).fill(-1), parts=[];
 for(const i of end.reverse())if(cls[i]===-1){
    const c=parts.length,cuts=[i];parts.push(cuts);cls[i]=c;
    for(let k=0;k<cuts.length;k++){tick();for(const j of reverse[cuts[k]])if(cls[j]===-1){cls[j]=c;cuts.push(j);}}
 }
 return parts.filter((xs,i)=>xs.every(j=>nodes[j].edges.every(e=>cls[e.j]===i))).map(c=>c.sort((a,b)=>a-b));
}
export function progressing(nodes){
 const p=nodes.map(()=>[]), n=nodes.map(g=>g.edges.filter(e=>cmp(e.dt,zero)===0).length),ready=[];
 for(const [i,g] of nodes.entries()){
   if(!n[i])ready.push(i);
   for(const e of g.edges)if(cmp(e.dt,zero)===0)p[e.j].push(i);
 }
 for(let k=0;k<ready.length;k++)for(const q of p[ready[k]])if(--n[q]===0)ready.push(q);
 return ready.length===nodes.length;
}
export function stationary(nodes,part,tick){
 const idx=new Map(part.map((j,i)=>[j,i]));
 const A=part.map(j=>{
    const row=new Map();
    for(const e of nodes[j].edges){const i=idx.get(e.j);need(i!==undefined,'not a bottom class');
       row.set(i,add(row.get(i)??zero,e.p));}
    return row;
 });
 for(let k=A.length-1;k>0;k--){
   tick();
   const row=[...A[k]].filter(([j])=>j<k), denom=total(row.map(([,p])=>p));
   need(cmp(denom,zero)>0,'non-irreducible stationary class');
   for(let i=0;i<k;i++){
      const p=A[i].get(k);if(p===undefined)continue;
      const factor=div(p,denom);A[i].set(k,factor);
      for(const [j,q] of row){tick();A[i].set(j,add(A[i].get(j)??zero,mul(factor,q)));}
   }
 }
 const x=[one];
 for(let i=1;i<A.length;i++){tick();x.push(total(x.map((p,k)=>mul(p,A[k].get(i)??zero))));}
 const sum=total(x);return x.map(p=>div(p,sum));
}

// Do not use the GTH eliminator in the certificate verifier.
export function occupation(nodes,part,pi,width){
 const lookup=new Map(part.map((j,i)=>[j,i])),sum=Array(part.length).fill(zero),
    reward=Array(width).fill(zero);
 let duration=zero;
 need(pi.length===part.length&&pi.every(x=>cmp(x,zero)>0)&&cmp(total(pi),one)===0,
   'invalid stationary mass');
 for(const [i,j] of part.entries()){
    const edges=nodes[j].edges;
    need(cmp(total(edges.map(e=>e.p)),one)===0,'native stochastic row lost mass');
    for(const e of edges){
       const k=lookup.get(e.j);need(k!==undefined,'class is not closed');
       const f=mul(pi[i],e.p);sum[k]=add(sum[k],f);duration=add(duration,mul(f,e.dt));
       for(let q=0;q<width;q++)reward[q]=add(reward[q],mul(f,e.r[q]));
    }
 }
 need(sum.every((p,k)=>cmp(p,pi[k])===0),'wrong exact stationary-flow certificate');
 need(cmp(duration,zero)>0,'zero elapsed time in recurrent class');
 return {duration,reward,rates:reward.map(v=>div(v,duration))};
}
export const count=(i,n)=>Array.from({length:n},(_,j)=>i===j?one:zero);
export const rewardAdd=(a,b)=>a.map((x,i)=>add(x,b[i]));
export const rateText=o=>({duration:show(o.duration),reward:o.reward.map(show),rates:o.rates.map(show)});
