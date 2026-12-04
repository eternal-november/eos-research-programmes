// Finite observation-memory synthesis over a callback-to-callback
// semi-Markov chain. The native gate never sees these collapsed edges.
import {add,cmp,mul,parse as parseRate,Unsupported,zero} from '../interruptible-hybrid/source.mjs';
import {meter} from '../recurring-maintenance-synthesis/source.mjs';
import {ARTIFACT,digest,need,one,outcome,PROGRAM,read,stable,total} from './law.mjs';
import {bottom,count,occupation,rewardAdd,stationary} from './chain.mjs';
import {certifyNative,checkRate} from './checker.mjs';
const observation=s=>s.seen??'$entry';
const slot=(s,m)=>stable([m,observation(s)]);
function macro(L,tick){
 const width=L.floors.length, memo=new Map();
 return (s,act)=>{
    const k=stable([L.key(s),act]);if(memo.has(k))return memo.get(k);
    const todo=[{s,p:one,dt:zero,r:count(null,width),initial:true}],next=new Map();
    let ans;
    try{
      while(todo.length){
        tick();const f=todo.pop();
        if(!f.initial&&f.s.offered!==null){
           const id=stable([L.key(f.s),f.dt,f.r]), p=next.get(id)?.p??zero;
           next.set(id,{...f,p:add(p,f.p)});continue;
        }
        // The original finite recurrent profile proves that a silent chain
        // has at most one timer fire, two commits and rank-decreasing guards.
        for(const e of L.step(f.s,f.initial?act:null)){
           if(e.bad){ans={bad:e.bad};memo.set(k,ans);return ans;}
           todo.push({s:e.s,p:mul(f.p,e.p),dt:add(f.dt,e.dt),r:rewardAdd(f.r,count(e.service,width)),initial:false});
        }
      }
      const edges=[...next.values()];
      need(edges.length&&cmp(total(edges.map(e=>e.p)),one)===0,'callback summary lost mass');
      ans={edges};
    }catch(e){if(!(e instanceof Unsupported))throw e;ans={unknown:e.message};}
    memo.set(k,ans);return ans;
 };
}
function closedGraph(L,assign,memo,tick){
 const ix=new Map(),states=[],use=new Map();
 function insert(s,m){
    const k=stable([L.key(s),m]);if(ix.has(k))return ix.get(k);
    const j=states.length;states.push({s,m,edges:[]});ix.set(k,j);return j;
 }
 for(const root of L.initial)insert(root.s,0);
 for(const q of states){
    tick();const k=slot(q.s,q.m), row=assign.get(k);
    if(!row)return {hole:k,offered:observation(q.s),menu:L.menu(q.s)};
    if(!use.has(k))use.set(k,new Set());
    const Q=memo(q.s,row.act);
    if(Q.bad||Q.unknown)return Q;
    for(const e of Q.edges){
       const o=observation(e.s);use.get(k).add(o);
       q.edges.push({...e,j:insert(e.s,row.m)});
    }
 }
 return {states,use};
}
function compileImage(use,assign){
 const ids=new Map([...use.keys()].map((k,i)=>[k,i]));
 return {format:PROGRAM,role:'client',initial:ids.get(stable([0,'$entry'])),rows:[...use].map(([k,obs])=>{
    const r=assign.get(k);
    return {act:r.act,on:Object.fromEntries([...obs].sort().map(o=>[o,ids.get(stable([r.m,o]))]))};
 })};
}
// Search is shared by callers supplying a qualified private product. It
// is not an acceptance API: an independent original gate remains required.
export function searchRate(L,tick){
    const memo=macro(L,tick), assign=new Map();
    const stats={partialAssignments:0,closedCandidates:0,recurrentFloors:0,unresolvedCandidates:0};
    let residual;
    function find(){
       tick();stats.partialAssignments++;
       const G=closedGraph(L,assign,memo,tick);
       if(G.bad)return null;
       if(G.unknown){stats.unresolvedCandidates++;residual??=G.unknown;return null;}
       if(G.hole){
          for(const act of G.menu)for(let m=0;m<L.maxMemory;m++){
             assign.set(G.hole,{act,m});
             const r=find();if(r)return r;
             assign.delete(G.hole);
          }
          return null;
       }
       stats.closedCandidates++;
       const C=bottom(G.states,tick), rates=[];
       for(const c of C){
          const z=occupation(G.states,c,stationary(G.states,c,tick),L.floors.length);
          if(z.rates.some((x,j)=>cmp(x,L.floors[j])<0)){stats.recurrentFloors++;return null;}
          rates.push(z.rates);
       }
       return {p:compileImage(G.use,assign),rates,callbackStates:G.states.length};
    }
    const w=find();return {w,stats,residual};
}

export function compileRate(job,opts){
 return outcome(()=>{
    const L=read(job),{w,stats,residual}=searchRate(L,meter(opts));
    if(!w)return {status:residual?'stochastic-recurrent-unresolved':'no-rate-policy-in-declared-memory-grammar',reason:residual,maxMemory:L.maxMemory,...stats};
    const n=certifyNative(job,w.p,opts);
    if(n.status!=='original-rate-verified')return {status:'stochastic-original-gate-refused',native:n,...stats};
    const artifact={format:ARTIFACT,source:digest(job),image:digest(w.p),program:w.p,witness:n.witness};
    const checked=checkRate(job,artifact,opts);
    if(checked.status!=='original-rate-verified')return {status:'stochastic-original-gate-refused',native:checked,...stats};
    const compiledRates=[...new Set(w.rates.map(stable))].sort();
    const originalRates=[...new Set(checked.classes.map(c=>stable(c.rates.map(x=>parseRate(x)))))].sort();
    need(stable(compiledRates)===stable(originalRates),'native and callback physical rates disagree');
    return {status:'stochastic-rate-compiled',artifact,classes:checked.classes,
       callbackStates:w.callbackStates,originalCuts:checked.cuts,originalTransitions:checked.transitions,...stats};
 });
}
