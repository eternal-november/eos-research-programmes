// A new consumer of the existing recurrent native law, not a new
// actuator, probability descriptor, authority grant or clock.
import {SOURCE,dense,digest,exact,need,read,outcome,stable,PROGRAM} from '../stochastic-recurring-maintenance/law.mjs';
import {readResponseClauses} from '../temporal-obligations/clauses.mjs';

export const FORMAT='stochastic-recurrent-temporal-maintenance/v1';
export const ARTIFACT='checked-stochastic-recurrent-temporal/v1';
export {digest,exact,need,outcome,stable,PROGRAM};
const obj=x=>x!==null&&typeof x==='object'&&!Array.isArray(x);
const attrs={wait:[],cancel:['effective'],arm:['op','delay'],dispatch:['op','address'],fire:['op','address'],
 guard:['site'],commit:['op','address','site','pos','qualifying'],deliver:['label','owner']};
const own=(x,k)=>Object.hasOwn(x,k);
export function readJob(job){
 need(exact(job,['format','native','chance','maxMemory','rateFloors'])&&job.format===FORMAT&&obj(job.native?.mission),
   'expected recurrent native world and its authored clauses/floors');
 const {temporal,...mission}=job.native.mission;
 const base={...job,format:SOURCE,native:{...job.native,mission}};
 const L=read(base),M=L.M;
 need(exact(temporal,['coordinates','clauses'])&&dense(temporal.coordinates)&&
   new Set(temporal.coordinates.map(stable)).size===temporal.coordinates.length,'declare the temporal native state projection');
 const sites=new Map(M.components.map((c,i)=>[c.id,i]));
 const coordinates=temporal.coordinates.map(c=>{
    need(exact(c,['site','axis'])&&sites.has(c.site)&&Number.isSafeInteger(c.axis)&&
      c.axis>=0&&c.axis<M.components[sites.get(c.site)].n,'undeclared temporal native coordinate');
    return [sites.get(c.site),c.axis];
 });
 function selector(s){
   need(obj(s)&&own(attrs,s.kind),'unknown original recurrent event sort');
   for(const [k,v] of Object.entries(s))if(k!=='kind'){
      need(attrs[s.kind].includes(k),'unsupported original recurrent event field');
      const valid=k==='site'||k==='qualifying'?sites.has(v):k==='op'?own(M.ports,v):
        k==='label'?M.routes.has(v):k==='owner'?['client','provider'].includes(v):
        k==='address'?Object.values(M.ports).includes(v):
        k==='delay'?typeof v==='string'&&M.choices.some(q=>q[0]==='arm'&&q[2]===v):
        k==='pos'?Number.isSafeInteger(v)&&v>=0&&v<M.positions.length:typeof v==='boolean';
      need(valid,'unbound original recurrent event selection');
   }
   return s;
 }
 const R=readResponseClauses(temporal.clauses,coordinates.length,selector,need);
 return {L,base,R,coordinates,source:digest(job)};
}
export function physicalAtom(M,e){
 const {at,...event}=e.event;
 return e.service==null?event:{...event,qualifying:M.components[e.service].id};
}
