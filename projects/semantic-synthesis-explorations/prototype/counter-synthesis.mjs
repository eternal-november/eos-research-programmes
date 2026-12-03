import {integer,both,either,not,some,counterOracle} from "./counter-smt.mjs";
import {readCounterGame,checkCounterPremises} from "./counter-world.mjs";

const tagsLe=(x,y)=>x[0]===y[0]&&x.slice(1).every((p,i)=>p<=y[i+1]);
const covered=(from,to)=>from.every(p=>to.some(q=>tagsLe(p,q)));
const put=(antichain,item,gets=x=>x)=>{
 if(antichain.some(x=>covered(gets(x),gets(item))))return antichain;
 return [...antichain.filter(x=>!covered(gets(item),gets(x))),item];
};
const text=p=>p.map(integer);
const encode=p=>p.map(String);
const canonical=xs=>xs.reduce((A,p)=>{
 if(A.some(q=>tagsLe(p,q)))return A;
 return [...A.filter(q=>!tagsLe(q,p)),p];
},[]);
const minimal=xs=>xs.reduce((A,p)=>{
 if(A.some(q=>tagsLe(q,p)))return A;
 return [...A.filter(q=>!tagsLe(p,q)),p];
},[]);
function proofTools(m,query){
 const x=m.coordinates("x"),y=m.coordinates("y"),w=m.coordinates("w");
 const exists=(vs,p)=>query(some(vs,p))!==null;
 const up=(p,z)=>m.precedes(text(p),z);
 const region=(thresholds,z)=>both(m.domain(z),...thresholds.map(p=>not(up(p,z))));
 const disabled=(a,z)=>both(m.domain(z),not(m.enabled(a,z)));
 const hits=(F,G)=>G.every(p=>exists(x,both(F(x),up(p,x))));
 function points(F){
   let minima=[];
   while(true){
     const p=query(both(F(w),...minima.map(g=>not(up(g,w)))),w);
     if(!p)return minima;
     if(minima.some(g=>tagsLe(g,p))||exists([],not(F(text(p)))))
       throw Error("oracle returned an invalid point");
     minima=minima.filter(g=>!tagsLe(p,g));minima.push(p);
     if(minima.length>256)throw Error("counter point basis budget exhausted");
   }
 }
 return {x,y,exists,up,region,disabled,hits,points};
}

function synthesizeCounterSafety(job){
 try{
   const m=readCounterGame(job),query=counterOracle(1400),p=proofTools(m,query);
   const premise=checkCounterPremises(m,query);
   if(premise.status!=="checked-counter-premises")return premise;
   let id=0,attempts=0;
   const item=(points,why)=>({id:id++,points,why});
   let basis=p.points(m.bad).map(g=>item([g],null));
   const cached=new Map();
   const pointBasis=(key,F)=>{
     const s=JSON.stringify(key);
     if(!cached.has(s))cached.set(s,p.points(F));
     return cached.get(s);
   };
   const split=(list,pick)=>{
     let stage=[[]];
     for(const options of list){
       const next=[];
       for(const prefix of stage)for(const a of options){
         if(++attempts>50000)throw Error("counter obstruction budget exhausted");
         next.push(pick(prefix,a));
       }
       stage=next;
     }
     return stage;
   };
   const history=new Map(basis.map(g=>[g.id,g]));
   for(let round=0;;round++){
     if(round>128||basis.length>512)throw Error("counter fixed-point budget exhausted");
     for(const r of m.initialReports){
       const hit=basis.find(g=>p.hits(z=>m.initial(r,z),g.points));
       if(hit){
         const needed=new Set([hit.id]);
         for(const key of needed){
           for(const w of history.get(key).why??[])if(w.ref!==undefined)needed.add(w.ref);
         }
         const certificates=[...needed].sort((x,y)=>x-y).map(key=>{
           const g=history.get(key);return {id:key,points:g.points.map(encode),why:g.why};
         });
         return {status:"counter-obstruction",report:r,entry:hit.id,certificates};
       }
     }
     let changed=false, next=[...basis],opts=[];
     for(const a of m.commands){
       const disabled=pointBasis(["disabled",a],z=>p.disabled(a,z)).map(g=>
         ({points:[g],reason:{command:a}}));
       const possible=[...disabled];
       for(const g of basis)for(const r of m.reports){
         const lists=g.points.map(h=>pointBasis(["reaches",a,r,...encode(h)],z=>either(p.disabled(a,z),
           some(p.y,both(m.edge(a,r,z,p.y),p.up(h,p.y))))));
         for(const chosen of split(lists,(x,y)=>[...x,y]))
           possible.push({points:canonical(chosen),reason:{command:a,report:r,ref:g.id}});
       }
       let retained=[];
       for(const q of possible)retained=put(retained,q,z=>z.points);
       opts.push(retained);
     }
     for(const paths of split(opts,(x,y)=>[...x,y])){
       const G=canonical(paths.flatMap(a=>a.points));
       if(next.some(g=>covered(g.points,G)))continue;
       const newItem=item(G,paths.map(x=>x.reason));
       history.set(newItem.id,newItem);
       next=put(next,newItem,g=>g.points);changed=true;
     }
     if(!changed)break;
     basis=next;
   }
   // One chosen omitted generator member per losing obstruction. Each
   // resulting downward region is itself a winning belief.
   // Drop duplicate or contained regions at every stage. A later omitted
   // point intersects both regions with the same principal-upset complement,
   // so this pruning cannot remove the last cover of a winning belief.
   const regionSubset=(sub,sup)=>sup.every(p=>sub.some(q=>tagsLe(q,p)));
   let regions=[[]];
   for(const obstruction of basis){
     let retained=[];
     for(const thresholds of regions)for(const g of obstruction.points){
       if(++attempts>50000)throw Error("counter region budget exhausted");
       const R=minimal([...thresholds,g]);
       if(retained.some(other=>regionSubset(R,other)))continue;
       retained=retained.filter(other=>!regionSubset(other,R));
       retained.push(R);
     }
     if(retained.length>4096)throw Error("counter controller row budget exhausted");
     regions=retained;
   }
   const cover=(pred)=>regions.findIndex(R=>!p.exists(p.x,both(pred(p.x),not(p.region(R,p.x)))));
   const initial=[];
   for(const r of m.initialReports){
     if(!p.exists(p.x,m.initial(r,p.x)))continue;
     const dest=cover(x=>m.initial(r,x));
     if(dest<0)throw Error("no covering region for a checked winning initial belief");
     initial.push([r,dest]);
   }
   const source=m.coordinates("src");
   const rows=regions.map(R=>{
     const D=z=>p.region(R,z);
     const a=m.commands.find(a=>!p.exists(p.x,both(D(p.x),p.disabled(a,p.x)))&&
       m.reports.every(r=>cover(y=>some(source,both(D(source),m.edge(a,r,source,y))))>=0));
     if(a===undefined)throw Error("no command for a checked winning region");
     const branches=m.reports.flatMap(r=>p.exists([...p.x,...p.y],both(D(p.x),m.edge(a,r,p.x,p.y)))?
       [[r,cover(y=>some(source,both(D(source),m.edge(a,r,source,y))))]]:[]);
     return {region:R.map(encode),command:a,reports:branches};
   });
   return {status:"counter-candidate",image:{kind:"presburger-counter-image/v1",initial,rows}};
 }catch(e){return {status:"unresolved-counter-synthesis",reason:e.message};}
}
export {synthesizeCounterSafety};
