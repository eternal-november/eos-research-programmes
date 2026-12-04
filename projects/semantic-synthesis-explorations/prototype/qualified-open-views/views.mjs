// The split source has NO original joint coefficients. Native physical laws
// and target authorization determine incidence; two separate conditional
// views provide the masses. Full native coefficients are only gate inputs.
import {parse,show,cmp,zero} from '../interruptible-hybrid/source.mjs';
import {exact,need,readBoundary,same} from '../timed-open-capabilities/race.mjs';
import {cap,key,digest,meter} from '../stochastic-interruptible-interaction/law.mjs';
import {SOURCE as QUANT,deriveQuantitativeBoundary,originalJob} from '../quantitative-timed-interfaces/boundary.mjs';
import {compileQuantitativeClient,checkQuantitativeAssembly,recheckQuantitativeOriginal} from '../quantitative-timed-interfaces/client.mjs';
import {runStochasticRace} from '../stochastic-interruptible-interaction/synthesis.mjs';
import {proposeCoupling,checkCoupling} from './couple.mjs';

export const SOURCE='open-view-guard-source/v1', FACE='qualified-guard-face/v1';
const EVIDENCE='qualified-open-view-evidence/v1', ARTIFACT='qualified-open-view-boundary/v1';
const own=(x,k)=>Object.hasOwn(x,k);
const opt=s=>['transient','modeMap'].filter(k=>own(s,k));
const sort=(xs,f)=>[...xs].sort((a,b)=>key(f(a))<key(f(b))?-1:key(f(a))>key(f(b))?1:0);
const proofScope=source=>digest(source);
export const face=(source,kind,rows)=>({format:FACE,kind,scope:proofScope(source),rows});
function after(s){
 need(s&&exact(s,['format','native','lower','retained','initial',...opt(s)])&&s.format===SOURCE,'supply the guarded source without a joint chance table');
 const ctx=readBoundary(s.native);
 need(Array.isArray(s.initial)&&s.initial.length===ctx.j.initial.length,'keep supplied joint entry law');
 return ctx;
}
function normalizedDelivery(d){
 if(d===null)return null;
 need(Array.isArray(d)&&d.length===2&&typeof d[0]==='string','expected a queued label and delay or no packet');
 const t=parse(d[1]);need(cmp(t,zero)>=0,'negative queued delay');
 return [d[0],show(t)];
}
function readFace(s,x,kind){
 need(x&&exact(x,['format','kind','scope','rows'])&&x.format===FACE&&x.kind===kind&&x.scope===proofScope(s)&&
   Array.isArray(x.rows)&&x.rows.length>0,'missing, swapped or stale '+kind+' view');
 const map=new Map();
 for(const row of x.rows){
   need(exact(row,['mode','marginal'])&&typeof row.mode==='string'&&!map.has(row.mode)&&Array.isArray(row.marginal),
     'invalid or duplicate conditional view row');
   const m=new Map();
   for(const entry of row.marginal){
      need(exact(entry,['at','p']),'invalid marginal entry');
      const a=kind==='queued-route'?normalizedDelivery(entry.at):entry.at;
      need(kind==='queued-route'||typeof a==='string','physical outcome needs a named original mode');
      const k=key(a);need(!m.has(k),'duplicate marginal cell');
      m.set(k,{a,p:show(parse(entry.p))});
   }
   map.set(row.mode,m);
 }
 return map;
}
function incidence(ctx,q,tick){
 const {j}=ctx, es=own(j.modes,q)?j.modes[q].edges:[];
 need(es.length>0,'no native guarded source '+q);
 const guard=e=>[e.a.map(show),show(e.b),show(e.dwell)];
 need(es.every(e=>same(guard(e),guard(es[0]))),
   'unsupported guard partition: alternative predicates or dwell times differ in '+q);
 const pairs=[],seen=new Set();
 for(const e of es)for(const dt of e.report===null?[null]:j.routes[e.report]){
   tick();const d=dt===null?null:[e.report,show(dt)],k=key([e.to,d]);
   need(!seen.has(k),'unsupported profile: a joint signature does not distinguish native guard/reset alternatives in '+q);
   seen.add(k);pairs.push({to:e.to,delivery:d});
 }
 return sort(pairs,x=>[x.to,x.delivery]);
}
function setup(s,views,tick){
 const c=after(s);
 need(exact(views,['physical','route']),'two separately qualified views required');
 const A=readFace(s,views.physical,'physical-successor'),B=readFace(s,views.route,'queued-route');
 need(same([...A.keys()].sort(),[...B.keys()].sort()),'views summarize different conditional guard rows');
 return [...A.keys()].sort().map(mode=>{
    const pairs=incidence(c,mode,tick), left=[...new Set(pairs.map(x=>x.to))].sort(),
          right=[...new Set(pairs.map(x=>key(x.delivery)))].sort();
    const a=A.get(mode),b=B.get(mode);
    need([...a.values()].every(x=>left.includes(x.a))&&[...b.keys()].every(k=>right.includes(k)),
      'view refers to a route or outcome outside native incidence in '+mode);
    return {mode,pairs,L:left.map(x=>a.get(key(x))?.p??'0'),R:right.map(k=>b.get(k)?.p??'0'),
       edges:pairs.map(x=>[left.indexOf(x.to),right.indexOf(key(x.delivery))])};
 });
}
const realize=(s,rows)=>({format:QUANT,native:s.native,lower:s.lower,retained:s.retained,
   ...Object.fromEntries(opt(s).map(k=>[k,s[k]])),chance:{initial:s.initial,rows}});
const compareViewInput=(s,v)=>digest([s,v]);
export function checkViewEvidence(source,views,witness,options){
 return cap(()=>{
   const tick=meter(options),rs=setup(source,views,tick);
   need(witness?.format===EVIDENCE&&witness.inputs===compareViewInput(source,views)&&Array.isArray(witness.rows)&&
       witness.rows.length===rs.length,'stale view evidence or missing conditional rows');
   const joined=[],summary=[];
   let incompatible=null, ambiguous=null;
   for(const [i,r] of rs.entries()){
       const w=witness.rows[i];need(w?.mode===r.mode,'evidence assigned to wrong native row');
       const k=checkCoupling(r.L,r.R,r.edges,w.proof,tick);
       if(k.kind==='incompatible'){incompatible??={status:'checked-incompatible-open-views',mode:r.mode};continue;}
       if(k.kind==='ambiguous'){
          const atoms=m=>r.pairs.map((x,i)=>({...x,p:show(parse(m[i]))}));
          ambiguous??={status:'checked-ambiguous-open-views',mode:r.mode,first:atoms(w.proof.first),second:atoms(w.proof.second)};
          continue;
       }
       joined.push({mode:r.mode,atoms:r.pairs.map((x,i)=>({...x,p:k.mass[i]}))});
       summary.push({mode:r.mode,authorized:r.pairs.length,positive:k.mass.filter(x=>x!=='0').length});
   }
   return incompatible??ambiguous??{status:'checked-exact-open-views',presented:realize(source,joined),summary};
 },'open-view-evidence-rejected');
}
export function deriveOpenViewBoundary(source,views,options){
 return cap(()=>{
   const tick=meter(options),rs=setup(source,views,tick);
   const rows=rs.map(r=>({mode:r.mode,proof:proposeCoupling(r.L,r.R,r.edges,tick)}));
   const evidence={format:EVIDENCE,inputs:compareViewInput(source,views),rows};
   const exactViews=checkViewEvidence(source,views,evidence,options);
   if(exactViews.status!=='checked-exact-open-views')return {...exactViews,evidence};
   const out=deriveQuantitativeBoundary(exactViews.presented,options);
   if(out.status!=='derived-quantitative-boundary')return out;
   return {status:'derived-open-view-boundary',artifact:{format:ARTIFACT,evidence,joint:out.artifact},summary:exactViews.summary};
 },'open-view-derivation-unresolved');
}
export function compileOpenViewClient(artifact,request,options){
 if(artifact?.format!==ARTIFACT)return {status:'open-view-derivation-unresolved',reason:'requires exact presented joint boundary'};
 return compileQuantitativeClient(artifact.joint.boundary,request,options);
}
// Gate-only comparison. Do not recover pair incidence or any coefficient
// for derivation from this separately authored original joint input.
function canonical(q){
 const raw=q.chance;
 need(exact(raw,['initial','rows'])&&Array.isArray(raw.initial)&&Array.isArray(raw.rows),'missing original joint law');
 const rows=sort(raw.rows,r=>r.mode).map(r=>{
   need(exact(r,['mode','atoms'])&&Array.isArray(r.atoms),'malformed original joint row');
   return {mode:r.mode,atoms:sort(r.atoms.map(a=>{
      need(exact(a,['to','delivery','p']),'malformed original joint atom');
      return {to:a.to,delivery:normalizedDelivery(a.delivery),p:show(parse(a.p))};
   }),a=>[a.to,a.delivery])};
 });
 return realize({native:q.native,lower:q.lower,retained:q.retained,initial:raw.initial.map(x=>show(parse(x))),
               ...Object.fromEntries(opt(q).map(k=>[k,q[k]]))},rows);
}
export function checkOpenViewAssembly(source,views,artifact,client,original,options){
 return cap(()=>{
   need(artifact?.format===ARTIFACT,'missing open view artifact');
   const v=checkViewEvidence(source,views,artifact.evidence,options);
   if(v.status!=='checked-exact-open-views')return v;
   need(original?.format===QUANT&&exact(original,['format','native','lower','retained','chance',...opt(original)]),
     'original joint quantitative source required');
   need(same(canonical(original),canonical(v.presented)),'native qualified joint rows or physical/target scope differ');
   const gate=checkQuantitativeAssembly(v.presented,artifact.joint,client,options);
   if(gate.status!=='checked-quantitative-assembly')return gate;
   // Check unchanged image against the independently supplied original
   // relation, not a third spelling of the two marginals.
   const g=recheckQuantitativeOriginal(original,client,options);
   if(g.status!=='native-timed-verified')return g;
   need(same(g.artifact.program,client.program)&&g.value===gate.value,'native image/value mismatch');
   return {status:'checked-open-view-assembly',value:g.value,native:g.artifact};
 },'open-view-evidence-rejected');
}
export function runOpenViewAssembly(source,views,artifact,client,original,options){
 const g=checkOpenViewAssembly(source,views,artifact,client,original,options);
 if(g.status!=='checked-open-view-assembly')return {status:'refused-before-dispatch',checked:g};
 return runStochasticRace(originalJob(original,client.request),g.native,options);
}
