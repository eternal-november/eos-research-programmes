// The family declares alternative fixed native jobs, not transition
// probabilities over model identities or an instruction to switch laws.
import {Budget,Unsupported,stable,digest} from '../interruptible-hybrid/source.mjs';
import {FORMAT as TEMPORAL,readJob} from '../temporal-recurrent-maintenance/source.mjs';
import {decorate} from '../temporal-recurrent-maintenance/relative.mjs';
import {checkReduction,referenceRegion} from '../evidence-placement/law-evidence.mjs';
import {offerTicket} from '../evidence-placement/source.mjs';
export {digest,stable,offerTicket};
export const FORMAT='persistent-law-temporal-rate/v1';
export const ARTIFACT='checked-persistent-law-temporal-rate/v1';
const obj=x=>x!==null&&typeof x==='object'&&!Array.isArray(x);
const own=(o,k)=>Object.hasOwn(o,k);
export const exact=(x,ks)=>obj(x)&&Object.keys(x).length===ks.length&&ks.every(k=>own(x,k));
const dense=x=>Array.isArray(x)&&Array.from({length:x.length},(_,i)=>i).every(i=>own(x,i))&&Object.keys(x).length===x.length;
const name=x=>typeof x==='string'&&/^[A-Za-z][A-Za-z0-9_-]{0,39}$/.test(x)&&!['constructor','prototype'].includes(x);
const integer=x=>Number.isSafeInteger(x)&&!Object.is(x,-0);
const uniq=x=>new Set(x).size===x.length;
export const same=(x,y)=>stable(x)===stable(y);
export const need=(x,msg)=>{if(!x)throw TypeError(msg);};
export function attempt(f,invalid='invalid-persistent-law-source'){
 try{return f();}catch(e){return {status:e.status??(e instanceof Unsupported||e instanceof Budget?
   'persistent-law-analysis-unresolved':invalid),reason:e.message};}
}
const cannot=(s)=>{throw new Unsupported(s);};
function fill(x,v,used){
 if(Array.isArray(x))return x.map(a=>fill(a,v,used));
 if(!obj(x))return x;
 if(exact(x,['parameter'])){
   need(typeof x.parameter==='string'&&own(v,x.parameter),'unbound numeric native law reference');
   used.add(x.parameter);return String(v[x.parameter]);
 }
 return Object.fromEntries(Object.entries(x).map(([k,y])=>[k,fill(y,v,used)]));
}
function noParameters(x){
 if(Array.isArray(x))return x.every(noParameters);
 return !obj(x)||!exact(x,['parameter'])&&Object.values(x).every(noParameters);
}
export function lawContext(job){
 const {mission,...native}=job.template.native;
 // This scope is a world/target premise. It neither fixes the mission
 // nor gives a native sensor. It binds every mutable physical and
 // stochastic premise, including the actual delivery/clock declaration.
 return digest({subject:job.subject,domain:job.domain,native,chance:job.template.chance});
}
function interfaceOf(J){
 const {M}=J.L;
 return {ports:M.ports,start:M.start,choices:M.choices,clock:M.clock,
   routes:[...M.routes].map(([l,r])=>({l,owner:r.owner,grant:r.grant})).sort((a,b)=>a.l.localeCompare(b.l)),
   sites:M.components.map(x=>x.id),floors:J.L.floors,maxMemory:J.L.maxMemory};
}
export function read(job){
 need(exact(job,['format','subject','domain','template','offers','records'])&&job.format===FORMAT,
   'expected a finite family of supplied recurrent law completions');
 need(exact(job.subject,['id','revision','entry'])&&Object.values(job.subject).every(name),'missing qualified world subject or entry');
 const {domain,template}=job;
 need(exact(domain,['axes','admitted'])&&obj(domain.axes)&&Object.keys(domain.axes).length>0&&
   Object.entries(domain.axes).every(([k,vs])=>name(k)&&dense(vs)&&vs.length&&vs.every(integer)&&uniq(vs)),
   'missing exact integer parameter carrier');
 if(!dense(domain.admitted)||domain.admitted.length>8)cannot('finite explicit admitted binding family required (at most eight)');
 if(domain.admitted.length===0)throw Object.assign(Error('no stated admitted law remains'),{status:'inconsistent-persistent-law-domain'});
 const axes=Object.keys(domain.axes);
 need(domain.admitted.every(z=>exact(z,['id','values'])&&name(z.id)&&exact(z.values,axes)&&
   axes.every(k=>domain.axes[k].includes(z.values[k])))&&uniq(domain.admitted.map(z=>z.id))&&
   uniq(domain.admitted.map(z=>stable(z.values))),'invalid or repeated admitted combined binding');
 need(exact(template,['format','native','chance','maxMemory','rateFloors'])&&template.format===TEMPORAL&&
   obj(template.native?.route)&&obj(template.native?.components),
    'supply an original stochastic temporal recurrent source template');
 const {native,chance,...fixed}=template,{components,route,...rest}=native,{legs,...routeFixed}=route;
 need(noParameters({fixed,rest,routeFixed}),'numeric law holes may not occur in mission, observation authority, lattice or controller grammar');
 const context=lawContext(job),scopes=new Map(),original=domain.admitted.map(x=>x.id);
 let interfacePreset=null;
 for(const {id,values} of domain.admitted){
    const used=new Set(),local=fill(components,values,used),travel=fill(legs,values,used),weights=fill(chance,values,used);
    need(axes.every(k=>used.has(k)),'a law parameter must occur in a supplied physical or stochastic declaration');
    const complete={...template,native:{...native,components:local,route:{...route,legs:travel}},chance:weights};
    const J=readJob(complete),face=interfaceOf(J);
    if(interfacePreset===null)interfacePreset=face;
    else need(same(face,interfacePreset),'completion changed declared native views, grants or common requirements');
    scopes.set(id,{values,complete,J});
 }
 need(dense(job.offers)&&uniq(job.offers.map(o=>o?.id))&&job.offers.every(o=>
   exact(o,['id','producer','revision','axes'])&&[o.id,o.producer,o.revision].every(name)&&dense(o.axes)&&
   o.axes.length&&uniq(o.axes)&&o.axes.every(k=>own(domain.axes,k))),'invalid scoped regional law offer');
 need(dense(job.records)&&uniq(job.records.map(r=>r?.id))&&job.records.every(r=>
   exact(r,['id','offer','producer','revision','context','phase','box'])&&[r.id,r.offer,r.producer,r.revision].every(name)&&
   typeof r.context==='string'&&['before-native','after-native'].includes(r.phase)&&obj(r.box)),
   'malformed supplied world evidence record');
 return {job,scopes,original,context,interface:interfacePreset,source:digest(job)};
}
export function admitted(m,evidence,{original=false}={}){
 if(evidence===null)return m.original;
 const accepted=checkReduction(m,evidence);
 if(!original)return accepted;
 const direct=referenceRegion(m,evidence.ticket,evidence.record);
 need(same(accepted,direct),'static proof disagrees with original admitted binding intersection');
 return direct;
}
export function union(m,ids){
 const worlds=new Map(ids.map(id=>[id,decorate(m.scopes.get(id).J)]));
 const first=worlds.values().next().value;
 const attach=(id,s)=>({...s,persistentLaw:id});
 const child=({persistentLaw,...s})=>[worlds.get(persistentLaw),s];
 // searchRate uses only initial support when requiring every reachable
 // bottom class. No cross-law probabilities are supplied or normalized.
 return {...first,
   initial:[...worlds].flatMap(([id,w])=>w.initial.map(r=>({s:attach(id,r.s)}))),
   key(s){const [w,x]=child(s);return stable([s.persistentLaw,w.key(x)]);},
   menu(s){const [w,x]=child(s);return w.menu(x);},
   step(s,a){
      const [w,x]=child(s);
      return w.step(x,a).map(e=>e.bad?e:{...e,s:attach(s.persistentLaw,e.s)});
   }
 };
}
