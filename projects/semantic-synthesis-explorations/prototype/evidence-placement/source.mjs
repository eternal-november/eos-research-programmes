import {readJob as readNative,FORMAT as TAPE,PROGRAM} from '../temporal-obligations/native-tape.mjs';
import {checked,require,exact,own,meter,digest} from '../guarded-causal-feedback/source.mjs';
import {stable,Unsupported,Budget} from '../interruptible-hybrid/source.mjs';

export const FORMAT='persistent-law-evidence-placement/v1';
export {PROGRAM,checked,require,exact,own,meter,digest,stable};
export const same=(a,b)=>stable(a)===stable(b);
const dense=x=>Array.isArray(x)&&x.length===Object.keys(x).length;
const object=x=>x!==null&&typeof x==='object'&&!Array.isArray(x);
const name=s=>typeof s==='string'&&/^[A-Za-z][A-Za-z0-9]{0,39}$/.test(s)&&!['constructor','prototype'].includes(s);
const integer=x=>Number.isSafeInteger(x)&&!Object.is(x,-0);
const invalid=(x,s)=>require(x,s,'invalid-evidence-placement-source');
const unresolved=(x,s)=>require(x,s,'evidence-placement-unresolved');

// Static qualification independent of the task's subsequent goal, but
// tied to this subject, exact plant/source entry, and original joint
// admitted law context. Target callback timing is not a law certificate.
export const lawContext=job=>digest({subject:job.subject,plant:job.profile.native.race.plant,domain:job.domain});
function instantiate(raw,theta,used){
 if(Array.isArray(raw))return raw.map(x=>instantiate(x,theta,used));
 if(!object(raw))return raw;
 if(exact(raw,['parameter'])){
   invalid(typeof raw.parameter==='string'&&own(theta,raw.parameter),'unbound numeric law parameter');
   used.add(raw.parameter);return String(theta[raw.parameter]);
 }
 return Object.fromEntries(Object.entries(raw).map(([k,v])=>[k,instantiate(v,theta,used)]));
}

export function readFamily(job){
 invalid(exact(job,['kind','subject','domain','profile','diagnostics','offers','records'])&&job.kind===FORMAT,
   'expected a persistent law family with a scoped evidence interface');
 invalid(exact(job.subject,['id','revision','entry'])&&Object.values(job.subject).every(name),
   'supply a qualified subject identifier, revision and initial regime');
 const {domain,profile}=job;
 invalid(exact(domain,['axes','admitted'])&&object(domain.axes)&&Object.keys(domain.axes).length>0&&
   Object.keys(domain.axes).every(name)&&Object.values(domain.axes).every(xs=>dense(xs)&&xs.length>0&&
      xs.every(integer)&&new Set(xs).size===xs.length),'invalid typed finite model parameter vocabulary');
 unresolved(dense(domain.admitted)&&domain.admitted.length>0,'supply a joint admitted model context');
 unresolved(domain.admitted.length<=8,'conflict search bound is eight authored complete bindings');
 const names=Object.keys(domain.axes);
 invalid(domain.admitted.every(a=>exact(a,['id','values'])&&name(a.id)&&exact(a.values,names)&&
     names.every(k=>domain.axes[k].includes(a.values[k])))&&new Set(domain.admitted.map(a=>a.id)).size===domain.admitted.length&&
     new Set(domain.admitted.map(a=>stable(a.values))).size===domain.admitted.length,'invalid or duplicate joint complete binding');
 invalid(exact(profile,['format','profile','native','lower','clauses'])&&profile.format===TAPE&&profile.profile==='addressed'&&
    object(profile.native?.race?.plant),'supply one addressed native guarded plant template, target, lower and temporal clauses');
 const scopes=new Map();
 for(const a of domain.admitted){
   const R=profile.native.race,used=new Set(),plant=instantiate(R.plant,a.values,used);
   invalid(same(R.plant.initial,plant.initial),'model completion may not change the declared initial population in this profile');
   const n={...profile,native:{...profile.native,race:{...R,plant}}};
   let native;
   try{native=readNative(n);}catch(e){
     if(e instanceof Unsupported||e instanceof Budget)require(false,e.message,'evidence-placement-unresolved');
     require(false,e.message,'invalid-evidence-placement-source');
   }
   scopes.set(a.id,{native,values:a.values});
 }
 const first=scopes.values().next().value.native;
 invalid([...scopes.values()].every(x=>same(x.native.choices,first.choices)),'completion changed the original target offered command vocabulary');
 invalid(dense(job.diagnostics)&&new Set(job.diagnostics).size===job.diagnostics.length&&job.diagnostics.every(op=>
   typeof op==='string'&&first.choices.some(x=>['arm','dispatch'].includes(x[0])&&x[1]===op)),
   'diagnostic tags must name original offered actions');
 invalid(dense(job.offers)&&new Set(job.offers.map(o=>o?.id)).size===job.offers.length&&job.offers.every(o=>
   exact(o,['id','producer','revision','axes'])&&[o.id,o.producer,o.revision].every(name)&&dense(o.axes)&&o.axes.length>0&&
    new Set(o.axes).size===o.axes.length&&o.axes.every(k=>own(domain.axes,k))),
   'evidence offers have a qualified producer and a declared finite projection');
 invalid(dense(job.records)&&new Set(job.records.map(r=>r?.id)).size===job.records.length&&job.records.every(r=>
    exact(r,['id','offer','producer','revision','context','phase','box'])&&[r.id,r.offer,r.producer,r.revision].every(name)&&
      typeof r.context==='string'&&['before-native','after-native'].includes(r.phase)&&object(r.box)),
    'malformed supplied law-evidence record');
 return {job,scopes,original:[...scopes.keys()],choices:first.choices,context:lawContext(job)};
}
export const isDiagnostic=(m,a)=>['arm','dispatch'].includes(a[0])&&m.job.diagnostics.includes(a[1]);
export const offerTicket=(m,offer)=>({scope:m.context,id:offer.id,producer:offer.producer,revision:offer.revision,axes:offer.axes});
