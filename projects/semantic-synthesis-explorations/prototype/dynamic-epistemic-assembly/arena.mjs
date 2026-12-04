import {openAssemblyPlantModel} from '../open-assembly.mjs';
export const J=JSON.stringify, positive=n=>Number.isSafeInteger(n)&&n>0;
export const scope=(p,reason,detail)=>{if(!p)throw Object.assign(Error(reason),{outside:true,detail});};
export const need=(p,reason,detail)=>{if(!p)throw Object.assign(Error(reason),{detail});};
export function group(xs,key){
 const m=new Map();
 for(const x of xs){const k=key(x);if(!m.has(k))m.set(k,[]);m.get(k).push(x);}
 return m;
}
const last=xs=>xs.at(-1);
const observation=(ds,m,i)=>J([m?.actor===i?m.op:null,ds[i]]);
const mark=(to,ds,move,at)=>({to,ds,move,at,o:[observation(ds,move,0),observation(ds,move,1)]});
const keyMove=m=>J([m.actor,m.kind,m.op,m.next]);

export function nativeArena(job,o){
 const m=openAssemblyPlantModel(job),{ids}=m;
 scope(ids.length===2&&job.specification.completion==='sure','requires two native actors and authored sure completion');
 const states=[],by=new Map(),roots=[],frames=new Map(),prefix=new Set();
 let branches=0;
 function add(c){
   const k=m.key(c);if(by.has(k))return by.get(k);
   need(states.length<o.maxNativeStates,'native state budget exhausted');
   const i=states.length,closed=m.closed(c);
   states.push({c,closed,good:m.invariant(c.x)&&(!closed||m.accept(c.x)),
      menus:new Map(m.grants(c).map(i=>[i,new Map()])),events:[],edges:[]});by.set(k,i);return i;
 }
 function frame(to,ds,move){
   const z=last(ds[0]);
   scope(ds[0].length>0&&ds[1].length>0&&z===last(ds[1]),'no actual common closing word',{deliveries:ds,move});
   for(const word of ds)for(const p of word.slice(0,-1))prefix.add(p);
   const old=frames.get(z),issued=move?.actor;
   scope(!old||old.closed===states[to].closed,'closing label does not identify native terminality',{label:z});
   scope(!old||issued===undefined||old.issued===undefined||old.issued===issued,
     'closing label does not identify the native command issuer',{label:z});
   frames.set(z,{closed:states[to].closed,issued:issued===undefined?old?.issued:issued});
 }
 for(const [i,c] of m.initial.entries()){
   const to=add(c), ds=c.initial;frame(to,ds,null);roots.push(mark(to,ds,null,{root:i}));
 }
 for(const s of states){
   if(s.closed)continue;
   for(const move of m.menu(s.c)){
     const {actor,op}=move,r=m.step(s.c,move);
     need(!r.unresolved,r.unresolved,{operation:op,raw:r.raw});
     let es=null;
     if(!r.error)es=r.edges.map((e,i)=>{
       need(branches++<o.maxNativeEdges,'native branch budget exhausted');
       const to=add(e.to);frame(to,e.delivered,move);
       return mark(to,e.delivered,move,{move,branch:i});
     });
     if(actor===null){if(es)s.events.push(...es);}
     else s.menus.get(actor).set(op,es);
     if(es)s.edges.push(...es);
   }
 }
 for(const p of prefix)scope(!frames.has(p),'a closing label also occurs inside a private word',{label:p});
 const index=edges=>[group(edges,e=>e.o[0]),group(edges,e=>e.o[1])];
 for(const s of states)s.by=index(s.edges);
 return {ids,states,roots,by:index(roots),branches};
}

// Synchronized triple in the sense of the hierarchy recognizer: a
// central history, one alternative per player's relation. Bits remember
// whether each alternative differs from the center for the other player.
export function findIncomparability(g,o){
 const seen=new Map(),todo=[];let combinations=0;
 function combine(e,byA,byB,prev=null){
   const A=byA[0].get(e.o[0])??[],B=byB[1].get(e.o[1])??[];
   for(const a of A)for(const b of B){
     need(combinations++<o.maxWitnessEdges,'observation witness edge budget exhausted');
     const left=Boolean(prev?.left||a.o[1]!==e.o[1]),right=Boolean(prev?.right||b.o[0]!==e.o[0]);
     const k=J([e.to,a.to,b.to,left,right]);
     if(left&&right){
       const trace=[{center:e.at,left:a.at,right:b.at}];
       for(let q=prev;q;q=q.prev)trace.push({center:q.e.at,left:q.a.at,right:q.b.at});
       return {trace:trace.reverse(),products:todo.length,combinations};
     }
     if(!seen.has(k)){
       need(todo.length<o.maxWitnessProducts,'observation witness product budget exhausted');
       const n={e,a,b,left,right,prev};seen.set(k,n);todo.push(n);
     }
   }
 }
 for(const e of g.roots){const loss=combine(e,g.by,g.by);if(loss)return loss;}
 for(const n of todo)for(const e of g.states[n.e.to].edges){
   const loss=combine(e,g.states[n.a.to].by,g.states[n.b.to].by,n);
   if(loss)return loss;
 }
 return {products:todo.length,combinations};
}

// Proof replay is deliberately direct: no interning, state product,
// learned rank or synthesized controller is an input to this test.
export function checkIncomparableWitness(job,trace){
 try{
   need(Array.isArray(trace)&&trace.length>0,'missing complete witness');
   const m=openAssemblyPlantModel(job);
   need(m.ids.length===2,'requires two native actors');
   const obs={};
   for(const arm of ['center','left','right']){
     const ci=trace[0]?.[arm]?.root;
     let c=m.initial[ci];need(c,'foreign witness root');
     const views=[[observation(c.initial,null,0)],[observation(c.initial,null,1)]];
     for(let i=1;i<trace.length;i++){
       need(!m.closed(c),'witness crosses native quiescence');
       const term=trace[i]?.[arm],move=m.menu(c).find(x=>keyMove(x)===keyMove(term.move));
       need(move,'witness crosses native authority');
       const e=m.step(c,move).edges?.[term.branch];need(e,'witness outcome outside original joint law');
       views[0].push(observation(e.delivered,move,0));views[1].push(observation(e.delivered,move,1));c=e.to;
     }
     obs[arm]=views;
   }
   need(J(obs.center[0])===J(obs.left[0])&&J(obs.center[1])!==J(obs.left[1])&&
     J(obs.center[1])===J(obs.right[1])&&J(obs.center[0])!==J(obs.right[0]),'no checked incomparable classes');
   return {status:'checked-native-incomparability',actors:m.ids,viewWords:obs};
 }catch(e){return {status:'incomparability-evidence-rejected',reason:e.message};}
}
