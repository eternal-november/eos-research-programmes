// One connected world (with qualified path events), one specification,
// and the existing at-hold-end target. No new command or observation.
import {add,cmp,zero} from '../rational.mjs';
import {KIND,exact,obj,dense,need,read,R,result,unset,digest} from '../connected-continuous-laws/source.mjs';
import {chart} from '../connected-continuous-laws/realization.mjs';
import {laws} from '../connected-continuous-laws/relation.mjs';
import {Budget} from '../interruptible-hybrid/source.mjs';
import {readResponseClauses} from '../temporal-obligations/clauses.mjs';
import {proveMode,dot} from './polynomial.mjs';

export const FORMAT='connected-held-path-events/v1';
export const IMAGE='checked-connected-held-path-event-image/v1';
export {digest,exact,need,result,unset};
const own=(a,k)=>Object.hasOwn(a,k), keys=Object.keys, uniq=a=>new Set(a).size===a.length;
const declared=s=>typeof s==='string'&&/^[A-Za-z][A-Za-z0-9_-]{0,46}$/.test(s);
function unsupported(ok,reason,requires={}){
 if(!ok)unset('unqualified-continuous-event-profile',reason,requires);
}
export function scoped(run,invalid='invalid-connected-event-source'){
 try{return run();}catch(e){
    if(e instanceof Budget)return {status:'connected-event-analysis-unresolved',reason:e.message};
    return result(()=>{throw e;},invalid);
 }
}
export function readPath(job){
 need(exact(job,['kind','world','analysis','specification','target','initial'])&&job.kind===FORMAT,
   'expected original connected held path-event presentation');
 need(obj(job.world)&&obj(job.specification),'expected world and one authored specification');
 const {crossings,...world}=job.world,{temporal,...specification}=job.specification;
 const D=read({...job,kind:KIND,world,specification});
 unsupported(D.lottery===null,'no authored joint stochastic path-event qualification');
 unsupported(D.initial.every(z=>z.box.every(([a,b])=>!cmp(a,b))),
     'exact event interpretation needs initial point atoms, not boxes');
 unsupported(Object.values(D.modes).every(m=>m.vertices.length===1),
     'a convex disturbance law is not one point path');
 const ports=new Map(D.target.ports.map(p=>[p.op,p.address]));
 unsupported(ports.size===keys(D.modes).length&&[...ports].every(([op])=>own(D.modes,op)),
     'each physical held mode needs one original target address');
 const durations=new Map();
 for(const [op,[lo,hi]] of Object.entries(D.target.holds)){
    const t=R(lo);unsupported(!cmp(t,R(hi)),'no qualified path order across a variable hold window',{operation:op});
    durations.set(op,t);
 }
 need(exact(specification,['procedure','accept','score','floors','flowSafety','flowGoal'])&&
   specification.accept===true&&specification.score===0&&dense(specification.floors)&&specification.floors.length&&
   specification.floors.every(x=>x==='0'),'this exact support route requires authored path and terminal facets, not a quantitative objective');
 need(D.initial.every(z=>z.g<specification.floors.length),'invalid initial support-group name');
 const menus=[];
 function procedure(p,depth=0){
   need(depth<=16,'finite procedure nesting bound exceeded');
   if(exact(p,['op','terms'])&&p.op==='seq'){
      need(dense(p.terms)&&p.terms.length,'empty authored procedure');for(const q of p.terms)procedure(q,depth+1);return;
   }
   const names=exact(p,['op','name'])&&p.op==='act'?[p.name]:
     exact(p,['op','names'])&&p.op==='choose'?p.names:null;
   need(dense(names)&&names.length&&uniq(names)&&names.every(x=>ports.has(x)),'unknown or duplicate command in original procedure');
   menus.push(names);
 }
 procedure(specification.procedure);
 unsupported(menus.length<=16,'bounded authored continuation exceeded');
 need(dense(crossings)&&crossings.length>0&&crossings.length<=24,'declare named affine strict-interior path events for the specification');
 const guards=new Map();
 for(const g of crossings){
    need(exact(g,['id','terms','bound'])&&declared(g.id)&&!guards.has(g.id)&&obj(g.terms)&&
      keys(g.terms).length>0&&keys(g.terms).every(k=>D.state.includes(k)),'invalid original state crossing');
    const coefficients=D.state.map(k=>own(g.terms,k)?R(g.terms[k]):zero);
    need(coefficients.some(p=>p.n),'crossing guard must be a proper affine hyperplane');
    guards.set(g.id,{a:coefficients,b:R(g.bound)});
 }
 need(exact(temporal,['coordinates','clauses'])&&dense(temporal.coordinates)&&uniq(temporal.coordinates)&&
    temporal.coordinates.every(k=>D.state.includes(k)),'declare the temporal clause projection of original differential state');
 const axes=temporal.coordinates.map(k=>D.state.indexOf(k));
 const attrs={issued:['operation'],crossing:['event','direction','operation'],delivered:['operation']};
 function selector(s){
   need(obj(s)&&own(attrs,s.kind),'selector needs a qualified original held event sort');
   for(const [k,v] of Object.entries(s))if(k!=='kind'){
     need(attrs[s.kind].includes(k)&&typeof v==='string','unsupported held event descriptor');
     need(k==='operation'?ports.has(v):k==='event'?guards.has(v):['rise','fall'].includes(v),'unbound held event descriptor');
   }
   return s;
 }
 const rules=readResponseClauses(temporal.clauses,axes.length,selector,need);
 return {D,rules,axes,guards,ports,durations,menus,source:digest(job),specification};
}
export function qualify(m,which,options={}){
 const L=laws(m.D,which,options,which==='component'?options.capabilities:undefined);
 const {flow,proof}=chart(m.D,L); // preserve the actual existing chart, not a new clock or sensor.
 const matrices=Object.fromEntries([...m.ports].map(([op])=>{
    const f=L[op].functions,A=m.D.rates.map(k=>f[k].a),b=m.D.rates.map(k=>f[k].c[0]);
    // Degree qualification is action-local. A still-open unused operation
    // does not poison a checked candidate, nor may it be forgotten in a no-policy result.
    return [op,{f,A,b}];
 }));
 const reportAxes=m.D.target.reports.map((_,i)=>flow.grid[i].map(R));
 const reports=(end,active)=>{
   const {f}=matrices[active];
   const exactSamples=m.D.target.reports.map(k=>{
     const i=m.D.state.indexOf(k);
     return i>=0?end[i]:dot(f[k].a,end); // Offset below is from the original law.
   }).map((x,i)=>{
     const k=m.D.target.reports[i];
     if(!own(f,k))return x;
     return add(x,f[k].c[0]);
   });
   let bins=[[]];
   for(const [i,cuts] of reportAxes.entries()){
      const v=exactSamples[i],ids=cuts.flatMap((a,j)=>j+1<cuts.length&&cmp(a,v)<=0n&&cmp(v,cuts[j+1])<=0n?[j]:[]);
      if(!ids.length)unset('unqualified-native-sampled-delivery','original report lies outside its declared quantizer',{quantity:m.D.target.reports[i]});
      bins=bins.flatMap(b=>ids.map(j=>[...b,j]));
   }
   return bins.map(b=>'sample:'+JSON.stringify(b));
 };
 return {...m,matrices,reports,reportChart:proof.chart};
}
export const manifest=(m,image)=>({format:IMAGE,source:m.source,digest:digest(image)});
export function transitions(m,op){
 const n=m.matrices[op];proveMode(n.A);return n;
}
