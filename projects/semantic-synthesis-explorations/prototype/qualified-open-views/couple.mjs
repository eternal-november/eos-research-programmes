// Exact face assembly on a declared finite incidence, with separate checking.
import {parse,show,add,sub,div,cmp,zero,rat} from '../interruptible-hybrid/source.mjs';
import {need} from '../timed-open-capabilities/race.mjs';
const one=rat(1n),two=rat(2n), sum=xs=>xs.reduce(add,zero);
const pos=x=>cmp(x,zero)>0, nonnegative=x=>cmp(x,zero)>=0;
const min=(a,b)=>cmp(a,b)<0?a:b, eq=(a,b)=>cmp(a,b)===0;
const int=x=>Number.isSafeInteger(x)&&x>=0;

function shape(L,R,edges){
 need(Array.isArray(L)&&L.length>0&&Array.isArray(R)&&R.length>0&&Array.isArray(edges)&&edges.length>0,
      'nonempty finite faces and authorized incidence required');
 const l=L.map(x=>parse(x)),r=R.map(x=>parse(x));
 need(l.every(nonnegative)&&r.every(nonnegative)&&eq(sum(l),one)&&eq(sum(r),one),'each face must have mass one');
 const seen=new Set(),n=l.length+r.length;
 const E=edges.map(e=>{
   need(Array.isArray(e)&&e.length===2&&int(e[0])&&e[0]<l.length&&int(e[1])&&e[1]<r.length,'bad incidence edge');
   const [a,b]=e, k=a+':'+b;need(!seen.has(k),'parallel incidence edges require a mark to distinguish them');seen.add(k);
   return [a,l.length+b];
 });
 return {l,r,n,E};
}
function bfs(adj,start,stop,tick,skip=-1){
 const seen=new Set([start]),parent=new Map(),todo=[start];
 for(const v of todo){
   tick();if(v===stop){const path=[];let w=v;while(w!==start){const e=parent.get(w);path.unshift(e);w=e.from;}return {path};}
   for(const e of adj[v])if(e.id!==skip&&!seen.has(e.to)){seen.add(e.to);parent.set(e.to,e);todo.push(e.to);}
 }
 return {seen};
}
function feasible({l,r,n,E},tick){
 const S=n,T=n+1,adj=Array.from({length:n+2},()=>[]);
 const link=(a,b,cap)=>{
   const p={from:a,to:b,cap},q={from:b,to:a,cap:zero};p.rev=q;q.rev=p;
   adj[a].push(p);adj[b].push(q);return p;
 };
 l.forEach((w,i)=>link(S,i,w));r.forEach((w,i)=>link(l.length+i,T,w));
 const internal=E.map(([a,b])=>link(a,b,two));
 let moved=zero;
 while(cmp(moved,one)<0){
   const {path,seen}=bfs(adj.map(es=>es.filter(e=>pos(e.cap))),S,T,tick);
   if(!path)return {cut:[...seen].filter(i=>i<n).sort((a,b)=>a-b)};
   const w=path.reduce((a,e)=>min(a,e.cap),one);
   for(const e of path){e.cap=sub(e.cap,w);e.rev.cap=add(e.rev.cap,w);}
   moved=add(moved,w);
 }
 return {m:internal.map(e=>e.rev.cap)};
}
function residual({n,E},m){
 const adj=Array.from({length:n},()=>[]);
 E.forEach(([a,b],id)=>{
   adj[a].push({id,from:a,to:b,sign:1});
   if(pos(m[id]))adj[b].push({id,from:b,to:a,sign:-1});
 });
 return adj;
}
function margins({l,r,n,E},serialized){
 need(Array.isArray(serialized)&&serialized.length===E.length,'wrong allocation size');
 const a=serialized.map(s=>parse(s));need(a.every(nonnegative),'negative mass');
 const got=Array(n).fill(zero);
 E.forEach(([i,j],k)=>{got[i]=add(got[i],a[k]);got[j]=add(got[j],a[k]);});
 need([...l,...r].every((x,i)=>eq(x,got[i])),'allocation does not restrict to the two supplied faces');
 return a;
}
const setOf=(indices,n)=>{
 need(Array.isArray(indices)&&indices.every(i=>int(i)&&i<n)&&indices.length===new Set(indices).size,'bad residual cut');
 return new Set(indices);
};
export function proposeCoupling(L,R,edges,tick){
 const g=shape(L,R,edges), {m,cut}=feasible(g,tick);
 if(!m)return {kind:'incompatible',cut};
 const adj=residual(g,m),zeroCuts=[];
 for(const [i,[a,b]] of g.E.entries()){
   const {path,seen}=bfs(adj,b,a,tick,i);
   if(path){
     // Skip the same edge in both directions: a 2-cycle changes no mass.
     const drop=path.filter(e=>e.sign===-1);
     need(drop.length>0,'not a residual alternating cycle');
     const w=div(drop.reduce((v,e)=>min(v,m[e.id]),one),two),alt=m.slice();
     alt[i]=add(alt[i],w);
     for(const e of path)alt[e.id]=e.sign===1?add(alt[e.id],w):sub(alt[e.id],w);
     return {kind:'ambiguous',first:m.map(show),second:alt.map(show)};
   }
   if(!pos(m[i]))zeroCuts.push({edge:i,vertices:[...seen].sort((x,y)=>x-y)});
 }
 return {kind:'unique',mass:m.map(show),zeroCuts};
}
export function checkCoupling(L,R,edges,witness,tick){
 const g=shape(L,R,edges),{l,r,n,E}=g;
 need(witness&&typeof witness==='object','missing coupling witness');
 if(witness.kind==='incompatible'){
   const U=setOf(witness.cut,n);
   need(E.every(([i,j])=>!U.has(i)||U.has(j)),'infeasibility cut crosses authorized incidence');
   const value=add(sum(l.filter((_,i)=>!U.has(i))),sum(r.filter((_,j)=>U.has(l.length+j))));
   need(cmp(value,one)<0,'cut does not separate required mass');
   return {kind:witness.kind};
 }
 if(witness.kind==='ambiguous'){
   const a=margins(g,witness.first),b=margins(g,witness.second);
   need(a.some((x,i)=>!eq(x,b[i])),'identical allocations do not witness ambiguity');
   return {kind:witness.kind};
 }
 need(witness.kind==='unique','unknown coupling witness kind');
 const m=margins(g,witness.mass), adj=residual(g,m), by=new Map();
 need(Array.isArray(witness.zeroCuts),'missing forced-zero certificates');
 for(const e of witness.zeroCuts){
   tick();need(e&&int(e.edge)&&e.edge<E.length&&!pos(m[e.edge])&&!by.has(e.edge),'invalid forced-zero edge');
   const [a,b]=E[e.edge],U=setOf(e.vertices,n);
   need(U.has(b)&&!U.has(a),'forced-zero cut does not separate endpoints');
   for(const v of U){tick();need(adj[v].every(p=>p.id===e.edge||U.has(p.to)),'forced-zero cut is not closed');}
   by.set(e.edge,U);
 }
 const parent=Array.from({length:n},(_,i)=>i);
 function head(i){while(parent[i]!==i){tick();i=parent[i];}return i;}
 E.forEach(([a,b],i)=>{
   tick();if(!pos(m[i])){need(by.has(i),'uncertified zero edge');return;}
   a=head(a);b=head(b);need(a!==b,'positive incidence is not a forest');parent[a]=b;
 });
 return {kind:witness.kind,mass:m.map(show)};
}
