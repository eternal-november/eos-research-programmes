// This checker never uses a callback summary, search graph, memory
// assignment, or drift/rate result emitted by synthesis.
import {randomBytes} from 'node:crypto';
import {cmp,parse,show} from '../interruptible-hybrid/source.mjs';
import {meter} from '../recurring-maintenance-synthesis/source.mjs';
import {ARTIFACT,dense,digest,exact,need,outcome,PROGRAM,read,stable} from './law.mjs';
import {bottom,count,occupation,progressing,rateText,stationary} from './chain.mjs';
const same=(a,b)=>stable(a)===stable(b);
function validate(M,p){
 need(exact(p,['format','role','initial','rows'])&&p.format===PROGRAM&&p.role==='client'&&dense(p.rows)&&p.rows.length,
  'malformed stochastic recurrent executable');
 const ix=i=>Number.isSafeInteger(i)&&i>=0&&i<p.rows.length;
 need(ix(p.initial)&&p.rows.every(r=>exact(r,['act','on'])&&M.choices.some(a=>same(a,r.act))&&
   r.on!==null&&typeof r.on==='object'&&!Array.isArray(r.on)&&Object.values(r.on).every(ix)),
   'invalid authored authority or branch destination');
}
function update(p,pc,s){
 if(s.seen===null)return pc;
 return Object.hasOwn(p.rows[pc].on,s.seen)?p.rows[pc].on[s.seen]:null;
}
function trace(link,e){
 const a=[e];for(let x=link;x;x=x.parent)a.push(x.event);return a.reverse();
}
function graph(L,p,tick){
 validate(L.M,p);
 const ix=new Map(),ids=new Set(),nodes=[];
 function enter(s,pc,path){
    const k=stable([L.normalized(s),pc]);if(ix.has(k))return ix.get(k);
    const id=digest(k);need(!ids.has(id),'native state identifier collision');ids.add(id);
    const j=nodes.length;ix.set(k,j);nodes.push({s,pc,edges:[],path,id});return j;
 }
 const roots=L.initial.map(x=>({j:enter(x.s,p.initial,null),p:x.p}));
 for(let i=0;i<nodes.length;i++){
    tick();const n=nodes[i];
    for(const e of L.step(n.s,n.s.offered===null?null:p.rows[n.pc].act)){
       tick();if(e.bad)return {bad:e.bad,trace:trace(n.path,e.event)};
       const pc=update(p,n.pc,e.s);
       if(pc===null)return {bad:'no branch for delivered native report '+e.s.seen,trace:trace(n.path,e.event)};
       n.edges.push({j:enter(e.s,pc,{parent:n.path,event:e.event}),p:e.p,dt:e.dt,r:count(e.service,L.M.duties.length)});
    }
 }
 if(!progressing(nodes))return {bad:'reachable original zero-time cycle'};
 return {nodes,roots};
}
function checked(L,p,proof,tick){
 const G=graph(L,p,tick);
 if(G.bad)return {status:'original-rate-rejected',reason:G.bad,trace:G.trace};
 const C=bottom(G.nodes,tick), d=L.floors.length;
 need(C.length,'native chain has no reachable recurrent class');
 if(proof===undefined)proof=C.map(c=>{
    const pi=stationary(G.nodes,c,tick);
    return Object.fromEntries(c.map((j,i)=>[G.nodes[j].id,show(pi[i])]));
 });
 need(dense(proof)&&proof.length===C.length,'missing or extra recurrent class certificate');
 const readClass=(c,w)=>{
    const keys=c.map(j=>G.nodes[j].id);
    return w&&exact(w,keys)?occupation(G.nodes,c,keys.map(k=>parse(w[k])),d):null;
 };
 const used=new Set(),classes=[];
 for(const c of C){
    const i=proof.findIndex((w,i)=>!used.has(i)&&w&&exact(w,c.map(j=>G.nodes[j].id)));
    need(i>=0,'certificate does not cover an original reachable bottom class');
    used.add(i);const z=readClass(c,proof[i]);
    classes.push({cuts:c.length,...rateText(z),passes:z.rates.every((x,j)=>cmp(x,L.floors[j])>=0)});
 }
 if(classes.some(c=>!c.passes))return {status:'original-rate-rejected',reason:'reachable recurrent class misses an almost-sure physical rate floor',classes};
 return {status:'original-rate-verified',cuts:G.nodes.length,
   transitions:G.nodes.reduce((a,n)=>a+n.edges.length,0),entries:G.roots.length,classes,witness:proof};
}
export const certifyNative=(job,p,opts)=>outcome(()=>checked(read(job),p,undefined,meter(opts)),'original-rate-rejected');
export function checkRate(job,a,opts){
 return outcome(()=>{
    need(exact(a,['format','source','image','program','witness'])&&a.format===ARTIFACT&&a.source===digest(job)&&a.image===digest(a.program),
      'stale source or native executable');
    need(dense(a.witness),'missing original recurrent-class witness');
    return checked(read(job),a.program,a.witness,meter(opts));
 },'original-rate-rejected');
}
// Exact uniform integer rejection followed by weighted selection, as in
// the bounded stochastic driver; deterministic support override is only
// for conformance, never used to certify a probability.
function sampled(xs){
 if(xs.length===1)return xs[0];
 const d=xs.reduce((q,x)=>q*x.p[1],1n);
 const b=d.toString(2).length,mask=(1n<<BigInt(b))-1n;
 let r;
 do{r=BigInt('0x'+randomBytes(Math.ceil(b/8)).toString('hex'))&mask;}while(r>=d);
 for(const x of xs){
    r-=x.p[0]*(d/x.p[1]);if(r<0n)return x;
 }
 throw Error('authored probability mass not total at dispatch');
}
export function installRate(job,a,opts){
 const verdict=checkRate(job,a,opts);
 if(verdict.status!=='original-rate-verified')return {status:'refused-before-dispatch',verdict};
 const L=read(structuredClone(job)),P=structuredClone(a.program);
 const pick=(xs,i)=>i===undefined?sampled(xs):xs[i];
 return {status:'stochastic-rate-installed',verdict,start(i){
    const root=pick(L.initial,i);need(root,'unadmitted original entry');
    let s=root.s,pc=P.initial;
    return {next(i){
       const xs=L.step(s,s.offered===null?null:P.rows[pc].act), e=pick(xs,i);
       need(e&&!e.bad,'unadmitted original native stochastic step');
       pc=update(P,pc,e.s);need(pc!==null,'checked native branch disappeared');
       s=e.s;
       return {...e.event,weight:show(e.p),...(e.service===null?{}:{qualifying:L.M.components[e.service].id})};
    }};
 }};
}
